module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Deleted-Vertex Subgraphs and Bipartite-Bridge Odd-Component Bounds

Develops induced deleted-vertex subgraphs `delGraph H X` and their odd-component counts
`oddCompCount H X` on finite simple graphs, connects them to Tutte's `1`-factor theorem, and
proves the exact isolated-restoration identity, bipartite-bridge upper
bounds, and single-bridge lower bounds used in Claims 2.1 and 2.2.

## Main declarations

- `Papers.arxiv_2311_09042.delGraph`, `Papers.arxiv_2311_09042.oddCompCount`,
  `Papers.arxiv_2311_09042.isTutteViolator_iff_ncard_lt_oddCompCount`,
  `Papers.arxiv_2311_09042.tutte_oneFactor_iff_oddCompCount_le`: deleted-vertex induced subgraph
  $H - X$, its odd-component count $\mathrm{odd}(H - X)$, and Tutte's `1`-factor characterization.
- `Papers.arxiv_2311_09042.oddCompCount_sdiff_of_neighbors_subset`: exact odd-component count
  when restoring vertices whose neighbours all lie in the remaining deleted set.
- `Papers.arxiv_2311_09042.oddCompCount_bipartite_bridge`: upper bounds on
  $\mathrm{odd}(H - X)$ via a complete bipartite bridge $(B, A)$.
- `Papers.arxiv_2311_09042.oddCompCount_union_ge_of_single_bridge`: lower bounds on
  $\mathrm{odd}(H - (X \cup B))$ when deleting across a bridge $(B, A)$ with
  $N_H(A) \subseteq X \cup B$.

## Source correspondence

- Section 1 and supporting odd-component lemmas for Section 2.1 of `arXiv:2311.09042`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Function

variable {W : Type*}

/-- The induced subgraph `H - X` obtained by deleting a vertex set `X : Set W` from `H`. -/
abbrev delGraph (H : SimpleGraph W) (X : Set W) :
    SimpleGraph ((⊤ : H.Subgraph).deleteVerts X).verts :=
  ((⊤ : H.Subgraph).deleteVerts X).coe

/-- The number of connected components of `H - X` having odd cardinality. -/
noncomputable def oddCompCount (H : SimpleGraph W) (X : Set W) : ℕ :=
  (delGraph H X).oddComponents.ncard

/-- Unfolding equality for `oddCompCount`. -/
theorem oddCompCount_def (H : SimpleGraph W) (X : Set W) :
    oddCompCount H X = (delGraph H X).oddComponents.ncard := by rw [oddCompCount]

/-- `H.IsTutteViolator X` holds if and only if `X.ncard < oddCompCount H X`. -/
theorem isTutteViolator_iff_ncard_lt_oddCompCount {H : SimpleGraph W} {X : Set W} :
    H.IsTutteViolator X ↔ X.ncard < oddCompCount H X := by rw [oddCompCount_def]; rfl

/-- Tutte's `1`-factor theorem expressed via `oddCompCount`: a finite simple graph `H` admits a
`1`-factor (`IsPerfectMatching`) if and only if `oddCompCount H S ≤ S.ncard` for every subset
`S : Set W`. -/
theorem tutte_oneFactor_iff_oddCompCount_le (H : SimpleGraph W) [Finite W] :
    (∃ M : H.Subgraph, M.IsPerfectMatching) ↔ ∀ S : Set W, oddCompCount H S ≤ S.ncard := by
  rw [SimpleGraph.tutte]
  exact forall_congr' fun S ↦ by rw [isTutteViolator_iff_ncard_lt_oddCompCount, not_lt]

/-- Every vertex of `delGraph H X` lies outside `X`. -/
theorem delVert_notMem {H : SimpleGraph W} {X : Set W}
    (v : ((⊤ : H.Subgraph).deleteVerts X).verts) : v.1 ∉ X := v.2.2

/-- Construct a vertex of `delGraph H X` from a vertex `w ∉ X`. -/
def mkDelVert (H : SimpleGraph W) (X : Set W) {w : W} (hw : w ∉ X) :
    ((⊤ : H.Subgraph).deleteVerts X).verts := ⟨w, ⟨Set.mem_univ w, hw⟩⟩

@[simp]
theorem mkDelVert_val (H : SimpleGraph W) (X : Set W) {w : W} (hw : w ∉ X) :
    (mkDelVert H X hw).1 = w := by rw [mkDelVert]

/-- Reconstructing `v` via `mkDelVert` returns `v`. -/
theorem mkDelVert_self {H : SimpleGraph W} {X : Set W}
    (v : ((⊤ : H.Subgraph).deleteVerts X).verts) :
    mkDelVert H X (delVert_notMem v) = v := Subtype.ext (mkDelVert_val ..)

/-- Adjacency in `delGraph H X` coincides with adjacency in `H`. -/
theorem delGraph_adj {H : SimpleGraph W} {X : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts X).verts} :
    (delGraph H X).Adj a b ↔ H.Adj a.1 b.1 := by
  change ((⊤ : H.Subgraph).deleteVerts X).Adj a.1 b.1 ↔ H.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, delVert_notMem a, Set.mem_univ _, delVert_notMem b, hadj⟩⟩

/-- Vertex inclusion from `H - X` into `H - Y` induced by `Y ⊆ X`. -/
def liftDelVert {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X)
    (v : ((⊤ : H.Subgraph).deleteVerts X).verts) :
    ((⊤ : H.Subgraph).deleteVerts Y).verts :=
  mkDelVert H Y (fun hvY ↦ delVert_notMem v (hYX hvY))

@[simp]
theorem liftDelVert_val {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X)
    (v : ((⊤ : H.Subgraph).deleteVerts X).verts) :
    (liftDelVert hYX v).1 = v.1 := by rw [liftDelVert, mkDelVert_val]

/-- Graph homomorphism `H - X →g H - Y` induced by `Y ⊆ X`. -/
def liftDelHom {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X) :
    delGraph H X →g delGraph H Y where
  toFun := liftDelVert hYX
  map_rel' hadj := by
    rw [delGraph_adj, liftDelVert_val, liftDelVert_val]; exact delGraph_adj.mp hadj

@[simp]
theorem liftDelHom_apply {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X)
    (v : ((⊤ : H.Subgraph).deleteVerts X).verts) :
    liftDelHom hYX v = liftDelVert hYX v := by rw [liftDelHom]; rfl

/-- `liftDelVert hYX` is injective. -/
theorem liftDelVert_injective {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X) :
    Function.Injective (liftDelVert (H := H) hYX) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- Pushing an odd component along `liftDelHom hYX` preserves oddness when its support is the exact
image of the original support. -/
theorem mem_oddComponents_map_of_supp_eq {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X)
    {C : (delGraph H X).ConnectedComponent} (hC : C ∈ (delGraph H X).oddComponents)
    (hsupp : (C.map (liftDelHom hYX)).supp = liftDelVert hYX '' C.supp) :
    C.map (liftDelHom hYX) ∈ (delGraph H Y).oddComponents := by
  change Odd (C.map (liftDelHom hYX)).supp.ncard
  rwa [hsupp, Set.ncard_image_of_injective _ (liftDelVert_injective hYX)]

/-- Splitting `oddCompCount H X` into components outside `bad` and components inside `bad`. -/
theorem oddCompCount_split_le_of_set [Finite W] {H : SimpleGraph W} {X : Set W}
    (bad : Set (delGraph H X).ConnectedComponent) :
    oddCompCount H X ≤ ((delGraph H X).oddComponents \ bad).ncard + bad.ncard := by
  classical
  rw [oddCompCount_def]
  have hsub : (delGraph H X).oddComponents ⊆ ((delGraph H X).oddComponents \ bad) ∪ bad :=
    fun C hC ↦ by_cases (fun h : C ∈ bad ↦ Or.inr h) (fun h ↦ Or.inl ⟨hC, h⟩)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- Embedding a set `S` disjoint from `X` via `mkDelVert` preserves `ncard`. -/
theorem ncard_range_mkDelVert {H : SimpleGraph W} {X S : Set W}
    (hSX : ∀ s ∈ S, s ∉ X) :
    (Set.range fun s : S ↦ mkDelVert H X (hSX s.1 s.2)).ncard = S.ncard := by
  rw [Set.ncard_range_of_injective, Nat.card_coe_set_eq]
  exact fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- The cardinality of the union of lifted supports over a family `S` of odd components has the same
parity as `S.ncard`. -/
theorem odd_ncard_biUnion_liftDelVert_supp_iff [Finite W] {H : SimpleGraph W} {Y X : Set W}
    (hYX : Y ⊆ X) {S : Set (delGraph H X).ConnectedComponent}
    (hSodd : S ⊆ (delGraph H X).oddComponents) :
    Odd (⋃ C ∈ S, liftDelVert hYX '' C.supp).ncard ↔ Odd S.ncard := by
  classical
  have hfinS : Fintype S := (Set.toFinite _).fintype
  have hU_eq : (⋃ C ∈ S, liftDelVert hYX '' C.supp) =
      ⋃ C : S, liftDelVert hYX '' C.1.supp := by ext b; simp
  have hU_disj : Pairwise (Disjoint on fun C : S ↦ liftDelVert hYX '' C.1.supp) := by
    intro C₁ C₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hval⟩
    have hw_eq := liftDelVert_injective hYX hval.symm; subst hw_eq
    exact hne (Subtype.ext (ConnectedComponent.eq_of_common_vertex hw₁ hw₂))
  have hU_card : (⋃ C : S, liftDelVert hYX '' C.1.supp).ncard = ∑ C : S, C.1.supp.ncard := by
    rw [Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hU_disj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun C _ ↦ Set.ncard_image_of_injective _ (liftDelVert_injective hYX)
  rw [hU_eq, hU_card, Finset.odd_sum_iff_odd_card_odd]
  have hAllOdd : ∀ C ∈ (Finset.univ : Finset S), Odd C.1.supp.ncard := fun C _ ↦ hSodd C.2
  rw [Finset.filter_true_of_mem hAllOdd, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Injectivity of `C ↦ C.map (liftDelHom hYX)` on components outside `bad` whose lifted supports
equal the image of their supports. -/
theorem injOn_map_liftDelHom {H : SimpleGraph W} {Y X : Set W} (hYX : Y ⊆ X)
    {bad : Set (delGraph H X).ConnectedComponent}
    (hsupp : ∀ C ∉ bad, (C.map (liftDelHom hYX)).supp = liftDelVert hYX '' C.supp) :
    Set.InjOn (fun C ↦ C.map (liftDelHom hYX)) ((delGraph H X).oddComponents \ bad) := by
  intro C₁ hC₁ C₂ hC₂ heq; dsimp only at heq
  obtain ⟨u₁, hu₁C⟩ := C₁.nonempty_supp
  have hu₁_mem : liftDelVert hYX u₁ ∈ (C₂.map (liftDelHom hYX)).supp := by
    rw [← heq, hsupp C₁ hC₁.2]; exact ⟨u₁, hu₁C, rfl⟩
  rw [hsupp C₂ hC₂.2] at hu₁_mem
  obtain ⟨u₂, hu₂C, hval⟩ := hu₁_mem
  have heq_u : u₁ = u₂ := liftDelVert_injective hYX hval.symm; subst heq_u
  exact ConnectedComponent.eq_of_common_vertex hu₁C hu₂C

/-- Surviving odd components outside `bad` contribute at most `oddCompCount H Y`. -/
theorem ncard_surviving_le_oddCompCount [Finite W] {H : SimpleGraph W} {Y X : Set W}
    (hYX : Y ⊆ X) {bad : Set (delGraph H X).ConnectedComponent}
    (hsupp : ∀ C ∉ bad, (C.map (liftDelHom hYX)).supp = liftDelVert hYX '' C.supp) :
    ((delGraph H X).oddComponents \ bad).ncard ≤ oddCompCount H Y :=
  Set.ncard_le_ncard_of_injOn (fun C ↦ C.map (liftDelHom hYX))
    (fun C hC ↦ mem_oddComponents_map_of_supp_eq hYX hC.1 (hsupp C hC.2))
    (injOn_map_liftDelHom hYX hsupp) (Set.toFinite _)

/-- Adding a distinct odd component `Kstar` to the lifted surviving odd components outside `bad`
bounds `((delGraph H X).oddComponents \ bad).ncard + 1` by `oddCompCount H Y`. -/
theorem ncard_surviving_add_one_le_oddCompCount [Finite W] {H : SimpleGraph W} {Y X : Set W}
    (hYX : Y ⊆ X) {bad : Set (delGraph H X).ConnectedComponent}
    {Kstar : (delGraph H Y).ConnectedComponent}
    (hsupp : ∀ C ∉ bad, (C.map (liftDelHom hYX)).supp = liftDelVert hYX '' C.supp)
    (hne : ∀ C ∉ bad, C.map (liftDelHom hYX) ≠ Kstar)
    (hKodd : Odd Kstar.supp.ncard) :
    ((delGraph H X).oddComponents \ bad).ncard + 1 ≤ oddCompCount H Y := by
  let liftComp (C : (delGraph H X).ConnectedComponent) := C.map (liftDelHom hYX)
  have hKnot : Kstar ∉ liftComp '' ((delGraph H X).oddComponents \ bad) := by
    rintro ⟨C, hC, hCK⟩; exact hne C hC.2 hCK
  have hsub : insert Kstar (liftComp '' ((delGraph H X).oddComponents \ bad)) ⊆
      (delGraph H Y).oddComponents := by
    rintro K (rfl | ⟨C, hC, rfl⟩)
    · exact hKodd
    · exact mem_oddComponents_map_of_supp_eq hYX hC.1 (hsupp C hC.2)
  have himg : (liftComp '' ((delGraph H X).oddComponents \ bad)).ncard =
      ((delGraph H X).oddComponents \ bad).ncard :=
    (Set.ncard_image_iff (Set.toFinite _)).mpr (injOn_map_liftDelHom hYX hsupp)
  rw [oddCompCount_def, ← himg, ← Set.ncard_insert_of_notMem hKnot]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Support of an isolated vertex in `delGraph H Z`. -/
theorem supp_connectedComponentMk_singleton {H : SimpleGraph W} {Z : Set W}
    (v : ((⊤ : H.Subgraph).deleteVerts Z).verts) (hiso : ∀ b, ¬ (delGraph H Z).Adj v b) :
    ((delGraph H Z).connectedComponentMk v).supp = {v} := by
  ext b; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ by subst h; exact Reachable.refl _⟩
  cases p.reverse with
  | nil => rfl
  | @cons _ w _ hadj _ => exact absurd hadj (hiso w)

private lemma reachable_avoiding_of_walk {H : SimpleGraph W} {Y X : Set W}
    {K : Set ((⊤ : H.Subgraph).deleteVerts Y).verts}
    (hXsub : ∀ w : W, (hw : w ∈ X \ Y) → mkDelVert H Y hw.2 ∈ K)
    {a b : ((⊤ : H.Subgraph).deleteVerts Y).verts} (q : (delGraph H Y).Walk a b)
    (ha : a ∉ K) (hb : b ∉ K)
    (hKclosed : ∀ {u v}, (delGraph H Y).Adj u v → u ∈ K → v ∈ K) :
    ∀ (haX : a.1 ∉ X) (hbX : b.1 ∉ X),
      (delGraph H X).Reachable (mkDelVert H X haX) (mkDelVert H X hbX) := by
  induction q with
  | nil => intro haX hbX; exact Reachable.refl _
  | @cons a e b hae q ih =>
    intro haX hbX
    have heK : e ∉ K := fun he ↦ ha (hKclosed hae.symm he)
    have heX : e.1 ∉ X := fun heX ↦ heK (mkDelVert_self e ▸ hXsub e.1 ⟨heX, delVert_notMem e⟩)
    have hadjX : (delGraph H X).Adj (mkDelVert H X haX) (mkDelVert H X heX) := by
      rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact delGraph_adj.mp hae
    exact hadjX.reachable.trans (ih heK hb heX hbX)

private lemma exists_odd_component_subset_of_odd_ncard [Finite W] {H : SimpleGraph W} {X : Set W}
    {remSet : Set ((⊤ : H.Subgraph).deleteVerts X).verts} (hrem_odd : Odd remSet.ncard)
    (hrem_closed : ∀ w ∈ remSet, ((delGraph H X).connectedComponentMk w).supp ⊆ remSet) :
    ∃ R₀ : (delGraph H X).ConnectedComponent,
      R₀ ∈ (delGraph H X).oddComponents ∧ R₀.supp ⊆ remSet := by
  classical
  by_contra hno; push Not at hno
  have hfinR : Fintype {R : (delGraph H X).ConnectedComponent // R.supp ⊆ remSet} :=
    Fintype.ofFinite _
  have hunionR : remSet =
      ⋃ R : {R : (delGraph H X).ConnectedComponent // R.supp ⊆ remSet}, R.1.supp := by
    ext w; simp only [Set.mem_iUnion]
    exact ⟨fun hw ↦ ⟨⟨(delGraph H X).connectedComponentMk w, hrem_closed w hw⟩,
      (ConnectedComponent.mem_supp_iff _ w).mpr rfl⟩, fun ⟨R, hwR⟩ ↦ R.2 hwR⟩
  have hdisjR : Pairwise (Disjoint on fun R :
      {R : (delGraph H X).ConnectedComponent // R.supp ⊆ remSet} ↦ R.1.supp) :=
    fun _ _ hne ↦ SimpleGraph.pairwise_disjoint_supp_connectedComponent _
      (fun h ↦ hne (Subtype.ext h))
  rw [hunionR, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _) hdisjR,
    finsum_eq_sum_of_fintype] at hrem_odd
  have hevenSum : Even (∑ R : {R : (delGraph H X).ConnectedComponent // R.supp ⊆ remSet},
      R.1.supp.ncard) := by
    rw [Finset.even_sum_iff_even_card_odd,
      Finset.filter_eq_empty_iff.mpr (fun R _ hodd ↦ hno R.1 hodd R.2), Finset.card_empty]
    exact Even.zero
  exact (Nat.not_odd_iff_even.mpr hevenSum) hrem_odd

/-- When `Y ⊆ X` and every vertex in `X \ Y` has all its `H`-neighbours inside `Y`, restoring
`X \ Y` adds `(X \ Y).ncard` isolated (hence odd) components without changing existing
components. -/
theorem oddCompCount_sdiff_of_neighbors_subset [Finite W] {H : SimpleGraph W} {Y X : Set W}
    (hYX : Y ⊆ X) (hiso : ∀ z ∈ X \ Y, ∀ w, H.Adj z w → w ∈ Y) :
    oddCompCount H Y = oddCompCount H X + (X \ Y).ncard := by
  classical
  have hisoY : ∀ (z : W) (hz : z ∈ X \ Y) (b : ((⊤ : H.Subgraph).deleteVerts Y).verts),
      ¬ (delGraph H Y).Adj (mkDelVert H Y hz.2) b := fun z hz b hadj ↦
    delVert_notMem b (hiso z hz b.1 (by have := delGraph_adj.mp hadj; simpa using this))
  have hcomp_iso : ∀ (z : W) (hz : z ∈ X \ Y),
      ((delGraph H Y).connectedComponentMk (mkDelVert H Y hz.2)).supp = {mkDelVert H Y hz.2} :=
    fun z hz ↦ supp_connectedComponentMk_singleton _ (hisoY z hz)
  have hreach_iff : ∀ u v : ((⊤ : H.Subgraph).deleteVerts X).verts,
      (delGraph H Y).Reachable (liftDelVert hYX u) (liftDelVert hYX v) ↔
        (delGraph H X).Reachable u v := by
    refine fun u v ↦ ⟨fun ⟨p⟩ ↦ ?_, fun hr ↦ hr.map (liftDelHom hYX)⟩
    have hr := reachable_avoiding_of_walk (Y := Y) (X := X) (K := {b | b.1 ∈ X})
      (fun _ hw ↦ by simp [hw.1]) p (by simp [delVert_notMem]) (by simp [delVert_notMem])
      (fun {a c} hac ha ↦ by
        exfalso
        exact hisoY a.1 ⟨ha, delVert_notMem a⟩ c ((mkDelVert_self a).symm ▸ hac))
      (by simp [delVert_notMem]) (by simp [delVert_notMem])
    have hu' : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
      Subtype.ext (by simp)
    have hv' : mkDelVert H X (show (liftDelVert hYX v).1 ∉ X by simp [delVert_notMem]) = v :=
      Subtype.ext (by simp)
    rwa [hu', hv'] at hr
  let fIso : ↑(X \ Y) → (delGraph H Y).oddComponents := fun z ↦
    ⟨(delGraph H Y).connectedComponentMk (mkDelVert H Y z.2.2), by
      change Odd ((delGraph H Y).connectedComponentMk (mkDelVert H Y z.2.2)).supp.ncard
      rw [hcomp_iso z.1 z.2, Set.ncard_singleton]; exact odd_one⟩
  have hfIso_inj : Function.Injective fIso := fun z₁ z₂ h ↦ by
    have hsupp := congrArg ConnectedComponent.supp (congrArg Subtype.val h)
    rw [hcomp_iso z₁.1 z₁.2, hcomp_iso z₂.1 z₂.2, Set.singleton_eq_singleton_iff] at hsupp
    exact Subtype.ext (by simpa using congrArg Subtype.val hsupp)
  have hsupp_map : ∀ (u : ((⊤ : H.Subgraph).deleteVerts X).verts),
      (((delGraph H X).connectedComponentMk u).map (liftDelHom hYX)).supp =
        liftDelVert hYX '' ((delGraph H X).connectedComponentMk u).supp := by
    intro u; ext b
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, ConnectedComponent.map_mk,
      liftDelHom_apply, ConnectedComponent.eq]
    refine ⟨fun hr ↦ ?_, fun ⟨w, hw, hwb⟩ ↦ hwb ▸ hw.map (liftDelHom hYX)⟩
    have hbX : b.1 ∉ X := fun hbX ↦ by
      have hmem : liftDelVert hYX u ∈
          ((delGraph H Y).connectedComponentMk (mkDelVert H Y (delVert_notMem b))).supp := by
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, mkDelVert_self]; exact hr.symm
      rw [hcomp_iso b.1 ⟨hbX, delVert_notMem b⟩, Set.mem_singleton_iff] at hmem
      exact delVert_notMem u ((by simpa using congrArg Subtype.val hmem : u.1 = b.1) ▸ hbX)
    let vb := mkDelVert H X hbX
    have hvb_eq : liftDelVert hYX vb = b := Subtype.ext (by simp [vb])
    exact ⟨vb, (hreach_iff vb u).mp (hvb_eq.symm ▸ hr), hvb_eq⟩
  let fLift : (delGraph H X).oddComponents → (delGraph H Y).oddComponents := fun C ↦
    ⟨C.1.map (liftDelHom hYX), by
      obtain ⟨u, hu⟩ := C.1.nonempty_supp
      refine mem_oddComponents_map_of_supp_eq hYX C.2 ?_
      rw [← (ConnectedComponent.mem_supp_iff C.1 u).mp hu]; exact hsupp_map u⟩
  have hfLift_inj : Function.Injective fLift := fun C₁ C₂ h ↦ Subtype.ext <| by
    obtain ⟨u₁, hu₁⟩ := C₁.1.nonempty_supp; obtain ⟨u₂, hu₂⟩ := C₂.1.nonempty_supp
    have hu₁' := (ConnectedComponent.mem_supp_iff C₁.1 u₁).mp hu₁
    have hu₂' := (ConnectedComponent.mem_supp_iff C₂.1 u₂).mp hu₂
    have hmap : C₁.1.map (liftDelHom hYX) = C₂.1.map (liftDelHom hYX) := congrArg Subtype.val h
    rw [← hu₁', ← hu₂', ConnectedComponent.map_mk, ConnectedComponent.map_mk,
      liftDelHom_apply, liftDelHom_apply, ConnectedComponent.eq, hreach_iff] at hmap
    rwa [← hu₁', ← hu₂', ConnectedComponent.eq]
  have hdisj_range : Disjoint (Set.range fIso) (Set.range fLift) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ ⟨C, hC⟩
    obtain ⟨u, hu⟩ := C.1.nonempty_supp
    have hmk : C.1.map (liftDelHom hYX) =
        (delGraph H Y).connectedComponentMk (mkDelVert H Y z.2.2) := congrArg Subtype.val hC
    rw [← (ConnectedComponent.mem_supp_iff C.1 u).mp hu, ConnectedComponent.map_mk,
      liftDelHom_apply] at hmk
    have hmem := (ConnectedComponent.mem_supp_iff _ _).mpr hmk
    rw [hcomp_iso z.1 z.2, Set.mem_singleton_iff] at hmem
    exact delVert_notMem u ((by simpa using congrArg Subtype.val hmem : u.1 = z.1) ▸ z.2.1)
  have hunion : (Set.univ : Set (delGraph H Y).oddComponents) =
      Set.range fIso ∪ Set.range fLift := by
    ext K; simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    obtain ⟨b, hb⟩ := K.1.nonempty_supp
    have hb' := (ConnectedComponent.mem_supp_iff K.1 b).mp hb
    by_cases hbX : b.1 ∈ X
    · refine Or.inl ⟨⟨b.1, ⟨hbX, delVert_notMem b⟩⟩, Subtype.ext ?_⟩
      change (delGraph H Y).connectedComponentMk (mkDelVert H Y (delVert_notMem b)) = K.1
      rw [mkDelVert_self, hb']
    · right
      let u := mkDelVert H X hbX
      let C := (delGraph H X).connectedComponentMk u
      have hKeq : C.map (liftDelHom hYX) = K.1 := by
        rw [ConnectedComponent.map_mk, liftDelHom_apply]
        exact (show liftDelVert hYX u = b from Subtype.ext (by simp [u])).trans rfl ▸ hb'
      have hCodd : C ∈ (delGraph H X).oddComponents := by
        change Odd C.supp.ncard
        rw [← Set.ncard_image_of_injective _ (liftDelVert_injective hYX), ← hsupp_map u, hKeq]
        exact K.2
      exact ⟨⟨C, hCodd⟩, Subtype.ext hKeq⟩
  rw [oddCompCount_def, oddCompCount_def, ← Nat.card_coe_set_eq,
    ← Set.ncard_univ (α := (delGraph H Y).oddComponents), hunion,
    Set.ncard_union_eq hdisj_range (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hfIso_inj, Set.ncard_range_of_injective hfLift_inj,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_comm]

/-- Bipartite-bridge bound when restoring `B = X \ Y` adjacent to `A ⊆ W \ X`:
1. `oddCompCount H X ≤ oddCompCount H Y + A.ncard`;
2. If `∃ x₀ ∉ X, ∀ a ∈ A, H.Adj a x₀`, then `oddCompCount H X ≤ oddCompCount H Y + 1`;
3. If `Odd ((X \ Y).ncard + A.ncard)`, then
   `oddCompCount H X ≤ oddCompCount H Y + (A.ncard - 1)`. -/
theorem oddCompCount_bipartite_bridge [Finite W] {H : SimpleGraph W} {Y X A : Set W}
    (hYX : Y ⊆ X) (hAX : Disjoint A X) (hBne : (X \ Y).Nonempty) (hAne : A.Nonempty)
    (hBnbr : ∀ z ∈ X \ Y, ∀ w, H.Adj z w → w ∈ X ∨ w ∈ A)
    (hBA : ∀ z ∈ X \ Y, ∀ a ∈ A, H.Adj z a) :
    oddCompCount H X ≤ oddCompCount H Y + A.ncard ∧
      ((∃ x₀ ∉ X, ∀ a ∈ A, H.Adj a x₀) → oddCompCount H X ≤ oddCompCount H Y + 1) ∧
      (Odd ((X \ Y).ncard + A.ncard) → oddCompCount H X ≤ oddCompCount H Y + (A.ncard - 1)) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hBne; obtain ⟨a₀, ha₀⟩ := hAne
  let Kstar : (delGraph H Y).ConnectedComponent :=
    (delGraph H Y).connectedComponentMk (mkDelVert H Y hz₀.2)
  have hz_mem_Kstar : ∀ {z : W} (hz : z ∈ X \ Y), mkDelVert H Y hz.2 ∈ Kstar.supp := by
    intro z hz; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    let va₀ := liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hAX ha₀))
    have h1 : (delGraph H Y).Adj (mkDelVert H Y hz.2) va₀ := by
      rw [delGraph_adj, mkDelVert_val, liftDelVert_val, mkDelVert_val]; exact hBA z hz a₀ ha₀
    have h2 : (delGraph H Y).Adj va₀ (mkDelVert H Y hz₀.2) := by
      rw [delGraph_adj, liftDelVert_val, mkDelVert_val, mkDelVert_val]
      exact (hBA z₀ hz₀ a₀ ha₀).symm
    exact h1.reachable.trans h2.reachable
  have ha_mem_Kstar : ∀ {a : W} (ha : a ∈ A),
      liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hAX ha)) ∈ Kstar.supp := by
    intro a ha; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (show (delGraph H Y).Adj _ _ by
      rw [delGraph_adj, liftDelVert_val, mkDelVert_val, mkDelVert_val]
      exact (hBA z₀ hz₀ a ha).symm).reachable
  have hwalk_hitA : ∀ {u : ((⊤ : H.Subgraph).deleteVerts X).verts}
      (C : (delGraph H X).ConnectedComponent)
      (huC : u ∈ C.supp) (huK : liftDelVert hYX u ∈ Kstar.supp),
      ∃ w ∈ C.supp, w.1 ∈ A := by
    intro u C huC huK
    have hreach : (delGraph H Y).Reachable (liftDelVert hYX u)
        (liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hAX ha₀))) :=
      ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff Kstar _).mp huK).trans
          ((ConnectedComponent.mem_supp_iff Kstar _).mp (ha_mem_Kstar ha₀)).symm)
    suffices ∀ {c d : ((⊤ : H.Subgraph).deleteVerts Y).verts}
        (q : (delGraph H Y).Walk c d) (hc : c.1 ∉ X)
        (hcC : mkDelVert H X hc ∈ C.supp) (hdA : d.1 ∈ A), ∃ w ∈ C.supp, w.1 ∈ A by
      have hu_eq : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
        Subtype.ext (by simp)
      exact this hreach.some _ (hu_eq.symm ▸ huC) (by simp [ha₀])
    intro c d q
    induction q with
    | nil => intro hc hcC hdA; exact ⟨_, hcC, hdA⟩
    | @cons c e d hce q ih =>
      intro hc hcC hdA
      by_cases heX : e.1 ∈ X
      · exact (hBnbr e.1 ⟨heX, delVert_notMem e⟩ c.1 (delGraph_adj.mp hce).symm).elim
          (fun hcX ↦ absurd hcX hc) (fun hcA ↦ ⟨_, hcC, hcA⟩)
      · have hceX : (delGraph H X).Adj (mkDelVert H X hc) (mkDelVert H X heX) := by
          rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact delGraph_adj.mp hce
        exact ih heX (C.mem_supp_of_adj_mem_supp hcC hceX) hdA
  let hitA : Set (delGraph H X).ConnectedComponent :=
    {C | ∃ u : ((⊤ : H.Subgraph).deleteVerts X).verts, u.1 ∈ A ∧ u ∈ C.supp}
  let liftComp (C : (delGraph H X).ConnectedComponent) := C.map (liftDelHom hYX)
  have hnotHit_supp : ∀ C ∉ hitA, (liftComp C).supp = liftDelVert hYX '' C.supp := by
    intro C hC; ext b
    simp only [liftComp, ConnectedComponent.mem_supp_iff, Set.mem_image]
    refine ⟨fun hr ↦ ?_, fun ⟨u, hu, hub⟩ ↦ ?_⟩
    · obtain ⟨u, huC⟩ := C.nonempty_supp
      have hu := (ConnectedComponent.mem_supp_iff C u).mp huC
      have hbu : (delGraph H Y).Reachable (liftDelVert hYX u) b := by
        rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply, ConnectedComponent.eq] at hr
        exact hr.symm
      have hu_notK : liftDelVert hYX u ∉ Kstar.supp := fun huK ↦
        let ⟨w, hwC, hwA⟩ := hwalk_hitA C huC huK; hC ⟨w, hwA, hwC⟩
      have hb_notK : b ∉ Kstar.supp := fun hbK ↦ hu_notK <| by
        rw [ConnectedComponent.mem_supp_iff] at hbK ⊢
        exact (ConnectedComponent.sound hbu).trans hbK
      have hbX : b.1 ∉ X := fun hbX ↦
        hb_notK (mkDelVert_self b ▸ hz_mem_Kstar ⟨hbX, delVert_notMem b⟩)
      have hreachX := reachable_avoiding_of_walk (fun _ hw ↦ hz_mem_Kstar hw) hbu.some hu_notK
        hb_notK (fun hadj huK ↦ Kstar.mem_supp_of_adj_mem_supp huK hadj)
        (by simp [delVert_notMem]) hbX
      have hu_eq : mkDelVert H X (show (liftDelVert hYX u).1 ∉ X by simp [delVert_notMem]) = u :=
        Subtype.ext (by simp)
      exact ⟨mkDelVert H X hbX, by rw [← hu, ConnectedComponent.eq]; exact (hu_eq ▸ hreachX).symm,
        Subtype.ext (by simp)⟩
    · subst hub; rw [← hu, ConnectedComponent.map_mk, liftDelHom_apply]
  have hnotHit_ne_Kstar : ∀ C ∉ hitA, liftComp C ≠ Kstar := fun C hC heq ↦ by
    obtain ⟨u, huC⟩ := C.nonempty_supp
    have huK : liftDelVert hYX u ∈ Kstar.supp := by
      rw [← heq, hnotHit_supp C hC]; exact ⟨u, huC, rfl⟩
    obtain ⟨w, hwC, hwA⟩ := hwalk_hitA C huC huK
    exact hC ⟨w, hwA, hwC⟩
  have hsurvive_le := ncard_surviving_le_oddCompCount hYX hnotHit_supp
  let witnessA (C : hitA) : A := ⟨C.2.choose.1, C.2.choose_spec.1⟩
  have hwitnessA_inj : Function.Injective witnessA := fun C₁ C₂ heq ↦ by
    have hv : (witnessA C₁).1 = (witnessA C₂).1 := congrArg Subtype.val heq
    have hu_eq : C₁.2.choose = C₂.2.choose := Subtype.ext hv
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex C₁.2.choose_spec.2
      (hu_eq.symm ▸ C₂.2.choose_spec.2))
  have hhitA_le_A : hitA.ncard ≤ A.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (s := A)]
    exact Nat.card_le_card_of_injective witnessA hwitnessA_inj
  have hsplit_X := oddCompCount_split_le_of_set (H := H) (X := X) hitA
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨x₀, hx₀X, hx₀A⟩
    let vx₀ := mkDelVert H X hx₀X
    have hhitA_le_one : hitA.ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff (Set.toFinite _)]
      rintro C₁ C₂ ⟨u₁, hu₁A, hu₁C⟩ ⟨u₂, hu₂A, hu₂C⟩
      have h1 : (delGraph H X).Adj u₁ vx₀ := by rw [delGraph_adj, mkDelVert_val]; exact hx₀A _ hu₁A
      have h2 : (delGraph H X).Adj u₂ vx₀ := by rw [delGraph_adj, mkDelVert_val]; exact hx₀A _ hu₂A
      exact ConnectedComponent.eq_of_common_vertex
        (C₁.mem_supp_of_adj_mem_supp hu₁C h1) (C₂.mem_supp_of_adj_mem_supp hu₂C h2)
    omega
  · intro hoddBA
    by_cases hfull : ((delGraph H X).oddComponents \ hitA).ncard + A.ncard ≤ oddCompCount H X
    · have hhitA_eq_A : hitA.ncard = A.ncard := by omega
      have hhitA_sub_odd : hitA ⊆ (delGraph H X).oddComponents := by
        by_contra hnsub
        obtain ⟨C₀, hC₀hit, hC₀notOdd⟩ := Set.not_subset.mp hnsub
        have hsub' : (delGraph H X).oddComponents ⊆
            ((delGraph H X).oddComponents \ hitA) ∪ (hitA \ {C₀}) := fun C hC ↦
          by_cases (fun h : C ∈ hitA ↦ Or.inr ⟨h, fun heq ↦ hC₀notOdd (heq ▸ hC)⟩)
            (fun h ↦ Or.inl ⟨hC, h⟩)
        have := Set.ncard_sdiff_singleton_add_one hC₀hit (Set.toFinite _)
        have := (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [oddCompCount_def] at hfull; omega
      have hKstar_supp : Kstar.supp =
          (Set.range (fun z : ↑(X \ Y) ↦ mkDelVert H Y z.2.2)) ∪
          (⋃ C ∈ hitA, liftDelVert hYX '' C.supp) := by
        ext b; simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro hbK
          by_cases hbX : b.1 ∈ X
          · exact Or.inl ⟨⟨b.1, ⟨hbX, delVert_notMem b⟩⟩, mkDelVert_self b⟩
          · right
            let vb := mkDelVert H X hbX
            let C := (delGraph H X).connectedComponentMk vb
            have hvb_eq : liftDelVert hYX vb = b := Subtype.ext (by simp [vb])
            obtain ⟨w, hwC, hwA⟩ := hwalk_hitA C
              ((ConnectedComponent.mem_supp_iff C vb).mpr rfl) (hvb_eq.symm ▸ hbK)
            exact ⟨C, ⟨w, hwA, hwC⟩, vb, (ConnectedComponent.mem_supp_iff C vb).mpr rfl, hvb_eq⟩
        · rintro (⟨z, rfl⟩ | ⟨C, ⟨u, huA, huC⟩, w, hwC, rfl⟩)
          · exact hz_mem_Kstar z.2
          · have haK := ha_mem_Kstar huA
            have hwu : (delGraph H X).Reachable w u := ConnectedComponent.eq.mp
              (((ConnectedComponent.mem_supp_iff C w).mp hwC).trans
                ((ConnectedComponent.mem_supp_iff C u).mp huC).symm)
            have hu_eq : liftDelVert hYX u =
                liftDelVert hYX (mkDelVert H X (Set.disjoint_left.mp hAX huA)) :=
              Subtype.ext (by simp)
            rw [ConnectedComponent.mem_supp_iff] at haK ⊢
            have h1 : (delGraph H Y).connectedComponentMk (liftDelVert hYX w) =
                (delGraph H Y).connectedComponentMk (liftDelVert hYX u) := by
              simpa [liftDelHom_apply] using ConnectedComponent.sound (hwu.map (liftDelHom hYX))
            rw [h1, hu_eq]; exact haK
      have hKstar_odd : Odd Kstar.supp.ncard := by
        have hdisj_BA : Disjoint (Set.range (fun z : ↑(X \ Y) ↦ mkDelVert H Y z.2.2))
            (⋃ C ∈ hitA, liftDelVert hYX '' C.supp) := by
          rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hU
          simp only [Set.mem_iUnion, Set.mem_image] at hU
          obtain ⟨_, _, w, _, hw⟩ := hU
          exact delVert_notMem w ((by simpa using congrArg Subtype.val hw : w.1 = z.1) ▸ z.2.1)
        have hB_card := ncard_range_mkDelVert (H := H) (X := Y) (S := X \ Y) (fun _ hz ↦ hz.2)
        have hU_even : Even (⋃ C ∈ hitA, liftDelVert hYX '' C.supp).ncard ↔ Even A.ncard := by
          rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even,
            odd_ncard_biUnion_liftDelVert_supp_iff hYX hhitA_sub_odd, hhitA_eq_A]
        rw [hKstar_supp, Set.ncard_union_eq hdisj_BA (Set.toFinite _) (Set.toFinite _),
          hB_card, Nat.odd_add, hU_even]
        exact Nat.odd_add.mp hoddBA
      have := ncard_surviving_add_one_le_oddCompCount hYX hnotHit_supp hnotHit_ne_Kstar hKstar_odd
      omega
    · omega

/-- Deleting `B` from `H - X` when `A` has all its neighbours inside `X ∪ B` creates at least
`A.ncard - 1` net odd components (and at least `A.ncard` when `Even (B.ncard + A.ncard)`). -/
theorem oddCompCount_union_ge_of_single_bridge [Finite W] {H : SimpleGraph W} {X B A : Set W}
    (hXB : Disjoint X B) (hBne : B.Nonempty) (hAne : A.Nonempty) (hAXB : Disjoint A (X ∪ B))
    (hBA : ∀ z ∈ B, ∀ a ∈ A, H.Adj z a)
    (hAnbr : ∀ a ∈ A, ∀ w, H.Adj a w → w ∈ X ∪ B) :
    oddCompCount H X + A.ncard ≤ oddCompCount H (X ∪ B) + 1 ∧
      (Even (B.ncard + A.ncard) → oddCompCount H X + A.ncard ≤ oddCompCount H (X ∪ B)) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hBne; obtain ⟨a₀, ha₀⟩ := hAne
  have hz₀X : z₀ ∉ X := Set.disjoint_right.mp hXB hz₀
  have ha₀XB : a₀ ∉ X ∪ B := Set.disjoint_left.mp hAXB ha₀
  let Kstar : (delGraph H X).ConnectedComponent :=
    (delGraph H X).connectedComponentMk (mkDelVert H X hz₀X)
  have hBA_in_Kstar : ∀ {w : W} (hw : w ∉ X), w ∈ B ∪ A → mkDelVert H X hw ∈ Kstar.supp := by
    rintro w hw (hwB | hwA)
    · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      let va₀ := mkDelVert H X (fun h ↦ ha₀XB (Or.inl h))
      have h1' : (delGraph H X).Adj (mkDelVert H X hw) va₀ := by
        rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact hBA w hwB a₀ ha₀
      have h2' : (delGraph H X).Adj va₀ (mkDelVert H X hz₀X) := by
        rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact (hBA z₀ hz₀ a₀ ha₀).symm
      exact h1'.reachable.trans h2'.reachable
    · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact (show (delGraph H X).Adj _ _ by
        rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact (hBA z₀ hz₀ w hwA).symm).reachable
  have hother_disj : ∀ C : (delGraph H X).ConnectedComponent, C ≠ Kstar →
      ∀ u ∈ C.supp, u.1 ∉ X ∪ B ∧ u.1 ∉ A := fun C hCK u hu ↦
    ⟨fun huXB ↦ huXB.elim (delVert_notMem u) fun huB ↦
      hCK (ConnectedComponent.eq_of_common_vertex hu
        (mkDelVert_self u ▸ hBA_in_Kstar (delVert_notMem u) (Or.inl huB))),
      fun huA ↦ hCK (ConnectedComponent.eq_of_common_vertex hu
        (mkDelVert_self u ▸ hBA_in_Kstar (delVert_notMem u) (Or.inr huA)))⟩
  let pushComp (C : (delGraph H X).ConnectedComponent)
      (hC : C ≠ Kstar) : (delGraph H (X ∪ B)).ConnectedComponent :=
    (delGraph H (X ∪ B)).connectedComponentMk
      (mkDelVert H (X ∪ B) (hother_disj C hC _ C.nonempty_supp.some_mem).1)
  have hpush_supp : ∀ (C : (delGraph H X).ConnectedComponent) (hC : C ≠ Kstar),
      (pushComp C hC).supp =
        {w : ((⊤ : H.Subgraph).deleteVerts (X ∪ B)).verts | ∃ u ∈ C.supp, u.1 = w.1} := by
    intro C hC
    let u₀ := C.nonempty_supp.some
    have hu₀_mem : u₀ ∈ C.supp := C.nonempty_supp.some_mem
    have hu₀ := (ConnectedComponent.mem_supp_iff C u₀).mp hu₀_mem
    have hu₀XB : u₀.1 ∉ X ∪ B := (hother_disj C hC u₀ hu₀_mem).1
    ext w
    simp only [pushComp, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
    constructor
    · intro hr
      have hwX : w.1 ∉ X := fun h ↦ delVert_notMem w (Or.inl h)
      refine ⟨mkDelVert H X hwX, ?_, mkDelVert_val ..⟩
      rw [← hu₀, ConnectedComponent.eq]
      have hmap := hr.map (liftDelHom (H := H) (X := X ∪ B) (Y := X) Set.subset_union_left)
      have h1 : liftDelHom Set.subset_union_left w = mkDelVert H X hwX := Subtype.ext (by simp)
      have h2 : liftDelHom Set.subset_union_left (mkDelVert H (X ∪ B) hu₀XB) = u₀ :=
        Subtype.ext (by simp)
      rwa [h1, h2] at hmap
    · rintro ⟨u, huC, hval⟩
      have hu_reach : (delGraph H X).Reachable u u₀ := ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C u).mp huC).trans hu₀.symm)
      have huK : u ∉ Kstar.supp := fun h ↦ hC (ConnectedComponent.eq_of_common_vertex huC h)
      have hu₀K : u₀ ∉ Kstar.supp := fun h ↦ hC (ConnectedComponent.eq_of_common_vertex hu₀_mem h)
      have hXsub : ∀ z : W, (hz : z ∈ (X ∪ B) \ X) → mkDelVert H X hz.2 ∈ Kstar.supp := by
        rintro z ⟨hzX | hzB, hnotX⟩
        · exact absurd hzX hnotX
        · exact hBA_in_Kstar hnotX (Or.inl hzB)
      have huXB' : u.1 ∉ X ∪ B := (hother_disj C hC u huC).1
      have hr := reachable_avoiding_of_walk hXsub hu_reach.some huK hu₀K
        (fun hadj haK ↦ Kstar.mem_supp_of_adj_mem_supp haK hadj) huXB' hu₀XB
      have hw_eq : mkDelVert H (X ∪ B) huXB' = w := Subtype.ext (by simp [hval])
      rwa [hw_eq] at hr
  have ha_iso : ∀ (a : W) (ha : a ∈ A),
      ((delGraph H (X ∪ B)).connectedComponentMk
        (mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB ha))).supp =
      {mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB ha)} :=
    fun a ha ↦ supp_connectedComponentMk_singleton _ fun e hae ↦
      delVert_notMem e (hAnbr a ha e.1
        (by have := delGraph_adj.mp hae; rwa [mkDelVert_val] at this))
  let S_other : Set (delGraph H (X ∪ B)).ConnectedComponent :=
    {R | ∃ (C : (delGraph H X).ConnectedComponent) (hC : C ∈ (delGraph H X).oddComponents)
      (hCK : C ≠ Kstar), R = pushComp C hCK}
  let S_A : Set (delGraph H (X ∪ B)).ConnectedComponent :=
    Set.range fun a : ↑A ↦ (delGraph H (X ∪ B)).connectedComponentMk
      (mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB a.2))
  have hS_other_equiv : S_other.ncard = ((delGraph H X).oddComponents \ {Kstar}).ncard := by
    let g : ↑((delGraph H X).oddComponents \ {Kstar}) → S_other := fun C ↦
      ⟨pushComp C.1 C.2.2, ⟨C.1, C.2.1, C.2.2, rfl⟩⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun C₁ C₂ h ↦ ?_, fun ⟨_, C, hC, hCK, hR⟩ ↦ ⟨⟨C, hC, hCK⟩, Subtype.ext hR.symm⟩⟩
      obtain ⟨u₁, hu₁C⟩ := C₁.1.nonempty_supp
      have hpush_eq : pushComp C₁.1 C₁.2.2 = pushComp C₂.1 C₂.2.2 := congrArg Subtype.val h
      have h1 : mkDelVert H (X ∪ B) (hother_disj C₁.1 C₁.2.2 u₁ hu₁C).1 ∈
          (pushComp C₂.1 C₂.2.2).supp := by
        rw [← hpush_eq, hpush_supp C₁.1 C₁.2.2]; exact ⟨u₁, hu₁C, (mkDelVert_val ..).symm⟩
      rw [hpush_supp C₂.1 C₂.2.2] at h1
      obtain ⟨u₂, hu₂C, hval⟩ := h1; rw [mkDelVert_val] at hval
      have heq_u : u₁ = u₂ := Subtype.ext hval.symm; subst heq_u
      exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hu₁C hu₂C)
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_coe_set_eq]
  have hS_A_card : S_A.ncard = A.ncard := by
    rw [Set.ncard_range_of_injective, Nat.card_coe_set_eq]
    intro a₁ a₂ h
    have hsupp := congrArg ConnectedComponent.supp h
    rw [ha_iso a₁.1 a₁.2, ha_iso a₂.1 a₂.2, Set.singleton_eq_singleton_iff] at hsupp
    exact Subtype.ext (by simpa using congrArg Subtype.val hsupp)
  have hdisj_OA : Disjoint S_other S_A := by
    rw [Set.disjoint_left]; rintro _ ⟨C, _, hCK, rfl⟩ ⟨a, ha⟩
    have hmem : mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB a.2) ∈ (pushComp C hCK).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr ha
    rw [hpush_supp C hCK] at hmem
    obtain ⟨u, huC, hval⟩ := hmem; rw [mkDelVert_val] at hval
    exact (hother_disj C hCK u huC).2 (hval.symm ▸ a.2)
  have hsub_OA : S_other ∪ S_A ⊆ (delGraph H (X ∪ B)).oddComponents := by
    rintro R (⟨C, hC, hCK, rfl⟩ | ⟨a, rfl⟩)
    · change Odd (pushComp C hCK).supp.ncard
      rw [hpush_supp C hCK]
      let emb : C.supp → ((⊤ : H.Subgraph).deleteVerts (X ∪ B)).verts := fun u ↦
        mkDelVert H (X ∪ B) (hother_disj C hCK u.1 u.2).1
      have hemb_inj : Function.Injective emb := fun _ _ h ↦
        Subtype.ext (Subtype.ext (by simpa [emb] using congrArg Subtype.val h))
      have heq_img : {w : ((⊤ : H.Subgraph).deleteVerts (X ∪ B)).verts |
          ∃ u ∈ C.supp, u.1 = w.1} = emb '' Set.univ := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, emb]
        exact ⟨fun ⟨u, hu, hval⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext (by simp [hval])⟩,
          fun ⟨u, hval⟩ ↦ ⟨u.1, u.2, by simpa using congrArg Subtype.val hval⟩⟩
      rw [heq_img, Set.ncard_image_of_injective _ hemb_inj, Set.ncard_univ, Nat.card_coe_set_eq]
      exact hC
    · change Odd ((delGraph H (X ∪ B)).connectedComponentMk
        (mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB a.2))).supp.ncard
      rw [ha_iso a.1 a.2, Set.ncard_singleton]; exact odd_one
  have hOA_le : S_other.ncard + A.ncard ≤ oddCompCount H (X ∪ B) := by
    have hcard_le := Set.ncard_le_ncard hsub_OA (Set.toFinite _)
    rwa [Set.ncard_union_eq hdisj_OA (Set.toFinite _) (Set.toFinite _), hS_A_card] at hcard_le
  have hS_other_ge : oddCompCount H X ≤ S_other.ncard + 1 := by
    rw [hS_other_equiv, oddCompCount_def]
    by_cases hKodd : Kstar ∈ (delGraph H X).oddComponents
    · have := Set.ncard_sdiff_singleton_add_one hKodd (Set.toFinite _); omega
    · rw [Set.sdiff_singleton_eq_self hKodd]; omega
  refine ⟨by omega, fun hevenBA ↦ ?_⟩
  by_cases hKodd : Odd Kstar.supp.ncard
  · have hS_other_card : S_other.ncard + 1 = oddCompCount H X := by
      rw [hS_other_equiv, Set.ncard_sdiff_singleton_add_one hKodd (Set.toFinite _),
        oddCompCount_def]
    let remSet : Set ((⊤ : H.Subgraph).deleteVerts (X ∪ B)).verts :=
      {w | liftDelVert Set.subset_union_left w ∈ Kstar.supp ∧ w.1 ∉ A}
    let embB : ↑B → ((⊤ : H.Subgraph).deleteVerts X).verts := fun z ↦
      mkDelVert H X (Set.disjoint_right.mp hXB z.2)
    let embA : ↑A → ((⊤ : H.Subgraph).deleteVerts X).verts := fun a ↦
      mkDelVert H X (fun h ↦ Set.disjoint_left.mp hAXB a.2 (Or.inl h))
    have hK_decomp : Kstar.supp =
        Set.range embB ∪ (Set.range embA ∪ liftDelVert Set.subset_union_left '' remSet) := by
      ext u; simp only [Set.mem_union, Set.mem_range, Set.mem_image, remSet, Set.mem_ofPred_eq]
      constructor
      · intro huK
        by_cases huB : u.1 ∈ B
        · exact Or.inl ⟨⟨u.1, huB⟩, Subtype.ext (mkDelVert_val ..)⟩
        · by_cases huA : u.1 ∈ A
          · exact Or.inr (Or.inl ⟨⟨u.1, huA⟩, Subtype.ext (mkDelVert_val ..)⟩)
          · have huXB : u.1 ∉ X ∪ B := fun h ↦ h.elim (delVert_notMem u) huB
            let w := mkDelVert H (X ∪ B) huXB
            have hwu : liftDelVert Set.subset_union_left w = u := Subtype.ext (by simp [w])
            exact Or.inr (Or.inr ⟨w, ⟨hwu.symm ▸ huK, by simpa [w] using huA⟩, hwu⟩)
      · rintro (⟨z, rfl⟩ | ⟨a, rfl⟩ | ⟨w, ⟨hwK, _⟩, rfl⟩)
        · exact hBA_in_Kstar (Set.disjoint_right.mp hXB z.2) (Or.inl z.2)
        · exact hBA_in_Kstar (fun h ↦ Set.disjoint_left.mp hAXB a.2 (Or.inl h)) (Or.inr a.2)
        · exact hwK
    have hrem_odd : Odd remSet.ncard := by
      have hd1 : Disjoint (Set.range embB)
          (Set.range embA ∪ liftDelVert Set.subset_union_left '' remSet) := by
        rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ (⟨a, ha⟩ | ⟨w, _, hw⟩)
        · exact Set.disjoint_left.mp hAXB a.2
            (Or.inr ((by simpa [embA, embB] using congrArg Subtype.val ha : a.1 = z.1) ▸ z.2))
        · exact delVert_notMem w
            (Or.inr ((by simpa [embB] using congrArg Subtype.val hw : w.1 = z.1) ▸ z.2))
      have hd2 : Disjoint (Set.range embA) (liftDelVert Set.subset_union_left '' remSet) := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨w, hw, hval⟩
        exact hw.2 ((by simpa [embA] using congrArg Subtype.val hval : w.1 = a.1) ▸ a.2)
      have hcB := ncard_range_mkDelVert (H := H) (X := X) (S := B)
        (fun _ hz ↦ Set.disjoint_right.mp hXB hz)
      have hcA := ncard_range_mkDelVert (H := H) (X := X) (S := A)
        (fun _ ha h ↦ Set.disjoint_left.mp hAXB ha (Or.inl h))
      have hcR : (liftDelVert Set.subset_union_left '' remSet).ncard = remSet.ncard :=
        Set.ncard_image_of_injective _ (liftDelVert_injective Set.subset_union_left)
      rw [hK_decomp, Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _), hcB, hcA, hcR,
        ← add_assoc, add_comm (B.ncard + A.ncard), Nat.odd_add] at hKodd
      exact hKodd.mpr hevenBA
    have hrem_closed :
        ∀ w ∈ remSet, ((delGraph H (X ∪ B)).connectedComponentMk w).supp ⊆ remSet := by
      intro w hw y hy
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hy
      refine ⟨?_, fun hyA ↦ ?_⟩
      · have hwK := hw.1; rw [ConnectedComponent.mem_supp_iff] at hwK ⊢
        exact (ConnectedComponent.sound (hy.map (liftDelHom Set.subset_union_left))).trans hwK
      · have hy_eq : mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB hyA) = y :=
          Subtype.ext (mkDelVert_val ..)
        have hmem : w ∈ ((delGraph H (X ∪ B)).connectedComponentMk
            (mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB hyA))).supp := by
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hy_eq]; exact hy.symm
        rw [ha_iso y.1 hyA, Set.mem_singleton_iff] at hmem
        exact hw.2 ((by simpa using congrArg Subtype.val hmem : w.1 = y.1).symm ▸ hyA)
    obtain ⟨R₀, hR₀odd, hR₀sub⟩ := exists_odd_component_subset_of_odd_ncard hrem_odd hrem_closed
    have hR₀_notMem : R₀ ∉ S_other ∪ S_A := by
      rintro (⟨C, _, hCK, hR₀eq⟩ | ⟨a, ha⟩)
      · obtain ⟨w, hwR₀⟩ := R₀.nonempty_supp
        have hwC : w ∈ (pushComp C hCK).supp := hR₀eq ▸ hwR₀
        rw [hpush_supp C hCK] at hwC
        obtain ⟨u, huC, hval⟩ := hwC
        have hu_eq : u = liftDelVert Set.subset_union_left w := Subtype.ext (by simp [hval])
        exact hCK (ConnectedComponent.eq_of_common_vertex (hu_eq ▸ huC) (hR₀sub hwR₀).1)
      · obtain ⟨w, hwR₀⟩ := R₀.nonempty_supp; dsimp only at ha
        have hmem : w ∈ ((delGraph H (X ∪ B)).connectedComponentMk
            (mkDelVert H (X ∪ B) (Set.disjoint_left.mp hAXB a.2))).supp := by rwa [ha]
        rw [ha_iso a.1 a.2, Set.mem_singleton_iff] at hmem
        exact (hR₀sub hwR₀).2 ((by simpa using congrArg Subtype.val hmem : w.1 = a.1).symm ▸ a.2)
    have hcard_le := Set.ncard_le_ncard (Set.insert_subset hR₀odd hsub_OA) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hR₀_notMem,
      Set.ncard_union_eq hdisj_OA (Set.toFinite _) (Set.toFinite _), hS_A_card,
      ← oddCompCount_def] at hcard_le
    omega
  · have hS_other_card : S_other.ncard = oddCompCount H X := by
      rw [hS_other_equiv, Set.sdiff_singleton_eq_self hKodd, oddCompCount_def]
    omega

end Papers.arxiv_2311_09042
