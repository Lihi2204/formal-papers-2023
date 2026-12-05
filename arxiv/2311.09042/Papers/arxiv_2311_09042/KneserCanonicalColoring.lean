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

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2311_09042.FactorVariants

/-!
# Canonical Distance-$2$ Edge-Colouring of the Odd Kneser Graph $KG(2r - 1, r - 1)$

Formalizes the canonical $(2r - 1)$-edge-colouring $c^*$ of the Kneser graph $KG(2r - 1, r - 1)$
(`SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)`) from Section 3 of Čada, Furuya, Kimura,
Ozeki, Purcell, and Yashima (`arXiv:2311.09042`), assigning to each edge $AB$ the unique element of
$[2r - 1] \setminus (A \cup B)$.

## Main declarations

- `Papers.arxiv_2311_09042.KVert`, `Papers.arxiv_2311_09042.centralIsoCanonical`: vertex type
  $\binom{\mathrm{Fin}(2r - 1)}{r - 1}$ of $KG(2r - 1, r - 1)$ and its canonical computable
  `Colex`-sorted enumeration `Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r`.
- `Papers.arxiv_2311_09042.kneserMissing`,
  `Papers.arxiv_2311_09042.kneserNeighborByColor`,
  `Papers.arxiv_2311_09042.kneserCanonicalColoring`: unique missing element of $A \cup B$,
  unique neighbour of $A$ along a missing colour $c \notin A$, and the canonical
  $\mathrm{Fin}(2r - 1)$-edge-colouring $c^*$.
- `Papers.arxiv_2311_09042.degree_kneserGraph_two_mul_sub_one`: $KG(2r - 1, r - 1)$ is
  $r$-regular for $r \ge 2$.
- `Papers.arxiv_2311_09042.connected_kneserGraph_two_mul_sub_one`: $KG(2r - 1, r - 1)$ is
  connected for $r \ge 2$.
- `Papers.arxiv_2311_09042.isDistanceEdgeColoring_two_kneserCanonicalColoring` and
  `Papers.arxiv_2311_09042.isDistanceColoredFFactor_kneserGraph_two_mul_sub_one`: $c^*$ is a
  distance-$2$-colouring of $KG(2r - 1, r - 1)$, making $KG(2r - 1, r - 1)$ its own
  distance-$2$-coloured $r$-factor.
- `Papers.arxiv_2311_09042.petersen_isDistanceColoredFFactor`: Petersen graph specialization
  $KG(5, 2)$ (`r = 3`).
- `Papers.arxiv_2311_09042.kneserA0`, `Papers.arxiv_2311_09042.kneserB0`,
  `Papers.arxiv_2311_09042.kneserMidColor`: distinguished disjoint $(r - 1)$-subsets
  $\{0, \dots, r - 2\}$ and $\{r, \dots, 2r - 2\}$ with shared colour $r - 1$ used in the
  distance-$2$ gadget $\bar{G}_H^c$.

## Source correspondence

- Section 3 (`main.tex:927-958`): definition of $KG(2r - 1, r - 1)$, canonical
  colouring $c^*$, $r$-regularity, connectedness, distance-$2$-colouring property, and Petersen
  graph illustration $KG(5, 2)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Vertices, Canonical Enumeration, and Missing-Element Colouring -/

section KneserBasics

/-- Vertex type of the odd Kneser graph $KG(2r - 1, r - 1)$: `(r - 1)`-subsets of
`Fin (2 * r - 1)`. -/
abbrev KVert (r : ℕ) := {s : Finset (Fin (2 * r - 1)) // s.card = r - 1}

/-- Canonical computable bijection `Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r`, sorting
`(r - 1)`-element subsets of `Fin (2 * r - 1)` by `Colex`. -/
def centralIsoCanonical (r : ℕ) : Fin ((2 * r - 1).choose (r - 1)) ≃ KVert r :=
  let P : Finset (Finset (Fin (2 * r - 1))) := Finset.univ.powersetCard (r - 1)
  let S : Finset (Colex (Finset (Fin (2 * r - 1)))) := P.map toColex.toEmbedding
  have hS : S.card = (2 * r - 1).choose (r - 1) := by
    simp [S, P, Finset.card_powersetCard]
  (S.orderIsoOfFin hS).toEquiv.trans
    { toFun := fun s ↦ ⟨ofColex s.1, by
        obtain ⟨t, ht, hEq⟩ := Finset.mem_map.mp s.2
        have hof : ofColex s.1 = t := by rw [← hEq]; exact ofColex_toColex t
        rw [hof]; exact (Finset.mem_powersetCard.mp ht).2⟩
      invFun := fun A ↦ ⟨toColex A.1, Finset.mem_map.mpr
        ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩, rfl⟩⟩
      left_inv := fun s ↦ Subtype.ext (toColex_ofColex s.1)
      right_inv := fun A ↦ Subtype.ext (ofColex_toColex A.1) }

/-- For disjoint `(r - 1)`-subsets `A, B` of `Fin (2 * r - 1)` (`2 ≤ r`), the complement
`univ \ (A ∪ B)` has cardinality `1`. -/
lemma card_univ_sdiff_union_eq_one {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1) :
    (Finset.univ \ (A.1 ∪ B.1)).card = 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint h, A.2, B.2]
  omega

/-- The unique element of `Fin (2 * r - 1)` outside `A ∪ B` for disjoint `A, B : KVert r`. -/
def kneserMissing (r : ℕ) (hr : 2 ≤ r) (A B : KVert r) (h : Disjoint A.1 B.1) :
    Fin (2 * r - 1) :=
  (Finset.univ \ (A.1 ∪ B.1)).min'
    (Finset.card_pos.mp (by rw [card_univ_sdiff_union_eq_one hr h]; omega))

/-- `Finset.univ \ (A ∪ B)` is the singleton `{kneserMissing r hr A B h}`. -/
lemma univ_sdiff_union_eq_singleton {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1) :
    Finset.univ \ (A.1 ∪ B.1) = {kneserMissing r hr A B h} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (card_univ_sdiff_union_eq_one hr h)
  have hmin : kneserMissing r hr A B h = c := by
    have hmem : kneserMissing r hr A B h ∈ Finset.univ \ (A.1 ∪ B.1) := Finset.min'_mem _ _
    rw [hc] at hmem; exact Finset.mem_singleton.mp hmem
  rw [hmin, hc]

/-- `c = kneserMissing r hr A B h` iff `c ∉ A.1 ∧ c ∉ B.1`. -/
theorem eq_kneserMissing_iff {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1)
    {c : Fin (2 * r - 1)} :
    c = kneserMissing r hr A B h ↔ c ∉ A.1 ∧ c ∉ B.1 := by
  rw [← Finset.mem_singleton, ← univ_sdiff_union_eq_singleton hr h, Finset.mem_sdiff,
    Finset.mem_union, not_or]
  simp

lemma kneserMissing_notMem_left {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1) :
    kneserMissing r hr A B h ∉ A.1 :=
  ((eq_kneserMissing_iff hr h).mp rfl).1

lemma kneserMissing_notMem_right {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1) :
    kneserMissing r hr A B h ∉ B.1 :=
  ((eq_kneserMissing_iff hr h).mp rfl).2

lemma kneserMissing_symm {r : ℕ} (hr : 2 ≤ r) {A B : KVert r} (h : Disjoint A.1 B.1) :
    kneserMissing r hr B A h.symm = kneserMissing r hr A B h :=
  (eq_kneserMissing_iff hr h).mpr
    ⟨kneserMissing_notMem_right hr h.symm, kneserMissing_notMem_left hr h.symm⟩

/-- The unique neighbour `(univ \ A) \ {c}` of `A : KVert r` in $KG(2r - 1, r - 1)$ along missing
colour `c ∉ A`. -/
def kneserNeighborByColor (r : ℕ) (hr : 2 ≤ r) (A : KVert r) (c : Fin (2 * r - 1))
    (hc : c ∉ A.1) : KVert r :=
  ⟨(Finset.univ \ A.1).erase c, by
    have hmem : c ∈ Finset.univ \ A.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, A.2]
    omega⟩

lemma mem_kneserNeighborByColor_iff {r : ℕ} (hr : 2 ≤ r) (A : KVert r) {c x : Fin (2 * r - 1)}
    (hc : c ∉ A.1) : x ∈ (kneserNeighborByColor r hr A c hc).1 ↔ x ≠ c ∧ x ∉ A.1 := by
  simp [kneserNeighborByColor]

lemma disjoint_kneserNeighborByColor {r : ℕ} (hr : 2 ≤ r) (A : KVert r) {c : Fin (2 * r - 1)}
    (hc : c ∉ A.1) : Disjoint A.1 (kneserNeighborByColor r hr A c hc).1 :=
  Finset.disjoint_left.mpr fun _ hxA hxB ↦ ((mem_kneserNeighborByColor_iff hr A hc).mp hxB).2 hxA

@[simp]
lemma kneserMissing_kneserNeighborByColor {r : ℕ} (hr : 2 ≤ r) (A : KVert r)
    {c : Fin (2 * r - 1)} (hc : c ∉ A.1) :
    kneserMissing r hr A (kneserNeighborByColor r hr A c hc)
      (disjoint_kneserNeighborByColor hr A hc) = c :=
  ((eq_kneserMissing_iff hr _).mpr ⟨hc, fun h ↦
    ((mem_kneserNeighborByColor_iff hr A hc).mp h).1 rfl⟩).symm

/-- Uniqueness of the colour-`c` neighbour of `A`: if `kneserMissing A B = c`, then
`B = kneserNeighborByColor r hr A c hc`. -/
theorem eq_kneserNeighborByColor_of_kneserMissing_eq {r : ℕ} (hr : 2 ≤ r) {A B : KVert r}
    (h : Disjoint A.1 B.1) {c : Fin (2 * r - 1)} (heq : kneserMissing r hr A B h = c) :
    B = kneserNeighborByColor r hr A c (heq ▸ kneserMissing_notMem_left hr h) := by
  apply Subtype.ext; ext x
  rw [mem_kneserNeighborByColor_iff]
  constructor
  · intro hxB
    exact ⟨fun hxc ↦ kneserMissing_notMem_right hr h (heq.symm ▸ hxc ▸ hxB),
      Finset.disjoint_right.mp h hxB⟩
  · rintro ⟨hxc, hxA⟩
    by_contra hxB
    exact hxc (((eq_kneserMissing_iff hr h).mpr ⟨hxA, hxB⟩).trans heq)

/-- If `c ∈ A.1` and `c ∉ X.1`, then `kneserNeighborByColor r hr X c hc ≠ A`. -/
lemma kneserNeighborByColor_ne_of_mem {r : ℕ} (hr : 2 ≤ r) {A X : KVert r}
    {c : Fin (2 * r - 1)} (hcA : c ∈ A.1) (hcX : c ∉ X.1) :
    kneserNeighborByColor r hr X c hcX ≠ A := fun h ↦
  ((mem_kneserNeighborByColor_iff hr X hcX).mp (h.symm ▸ hcA)).1 rfl

private def kneserColorRaw (r : ℕ) (hr : 2 ≤ r) (A B : KVert r) : Fin (2 * r - 1) :=
  if h : Disjoint A.1 B.1 then kneserMissing r hr A B h else ⟨0, by omega⟩

private lemma kneserColorRaw_symm (r : ℕ) (hr : 2 ≤ r) (A B : KVert r) :
    kneserColorRaw r hr A B = kneserColorRaw r hr B A := by
  unfold kneserColorRaw
  by_cases h : Disjoint A.1 B.1
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
      kneserMissing_symm]
  · rw [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false fun hs ↦ h hs.symm)]

/-- The **canonical colouring** $c^*$ of $KG(2r - 1, r - 1)$ (`main.tex:934-938`), assigning to
adjacent $(r - 1)$-subsets $A, B \subseteq \mathrm{Fin}(2r - 1)$ the unique element of
$\mathrm{Fin}(2r - 1) \setminus (A \cup B)$. -/
def kneserCanonicalColoring (r : ℕ) (hr : 2 ≤ r) :
    (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).EdgeLabeling (Fin (2 * r - 1)) :=
  fun e ↦ Sym2.lift ⟨kneserColorRaw r hr, kneserColorRaw_symm r hr⟩ e.1

@[simp]
lemma kneserCanonicalColoring_mk {r : ℕ} (hr : 2 ≤ r) {A B : KVert r}
    (h : s(A, B) ∈ (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).edgeSet) :
    kneserCanonicalColoring r hr ⟨s(A, B), h⟩ =
      kneserMissing r hr A B
        ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A B).mp
          ((SimpleGraph.kneserGraph _ _).mem_edgeSet.mp h)) := by
  have hdisj : Disjoint A.1 B.1 :=
    (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A B).mp
      ((SimpleGraph.kneserGraph _ _).mem_edgeSet.mp h)
  change kneserColorRaw r hr A B = _
  simp [kneserColorRaw, hdisj]

end KneserBasics

/-! ### Regularity, Connectedness, Distance-$2$ Colouring, and Petersen Witness -/

section KneserProperties

/-- **$r$-regularity of $KG(2r - 1, r - 1)$** (`main.tex:938-939`): for `2 ≤ r`, every vertex
`A : KVert r` has degree `r`. -/
theorem degree_kneserGraph_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) (A : KVert r) :
    (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).degree A = r := by
  let G := SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)
  have hr1 : 1 ≤ r - 1 := by omega
  have hfin : G.neighborFinset A =
      (Finset.univ \ A.1).attach.image (fun c ↦
        kneserNeighborByColor r hr A c.1 (Finset.mem_sdiff.mp c.2).2) := by
    ext B
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_attach, true_and,
      G, SimpleGraph.kneserGraph_adj_iff_disjoint hr1]
    constructor
    · intro hdisj
      refine ⟨⟨kneserMissing r hr A B hdisj, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, kneserMissing_notMem_left hr hdisj⟩⟩, ?_⟩
      exact (eq_kneserNeighborByColor_of_kneserMissing_eq hr hdisj rfl).symm
    · rintro ⟨c, rfl⟩
      exact disjoint_kneserNeighborByColor hr A _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin,
    Finset.card_image_of_injective _ (fun c₁ c₂ hEq ↦ by
      have hnot : c₁.1 ∉ (kneserNeighborByColor r hr A c₂.1 (Finset.mem_sdiff.mp c₂.2).2).1 := by
        rw [← hEq]; intro hm; exact ((mem_kneserNeighborByColor_iff hr A _).mp hm).1 rfl
      rw [mem_kneserNeighborByColor_iff] at hnot
      exact Subtype.ext (by_contra fun hne ↦ hnot ⟨hne, (Finset.mem_sdiff.mp c₁.2).2⟩)),
    Finset.card_attach, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, A.2]
  omega

/-- Neighbor-set `ncard` form of `degree_kneserGraph_two_mul_sub_one`. -/
theorem ncard_neighborSet_kneserGraph_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) (A : KVert r) :
    ((SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).neighborSet A).ncard = r := by
  rw [SimpleGraph.ncard_neighborSet, degree_kneserGraph_two_mul_sub_one hr A]

/-- Distinguished `(r - 1)`-subset $A_0 = \{0, \dots, r - 2\} \subseteq \mathrm{Fin}(2r - 1)$
(0-indexed counterpart of $\{1, \dots, r - 1\}$ in `main.tex:981`). -/
def kneserA0 (r : ℕ) (hr : 2 ≤ r) : KVert r :=
  ⟨Finset.univ.filter (fun k : Fin (2 * r - 1) ↦ k.1 < r - 1), by
    let f : Fin (r - 1) → Fin (2 * r - 1) := fun j ↦ ⟨j.1, by omega⟩
    have hbij : (Finset.univ.filter (fun k : Fin (2 * r - 1) ↦ k.1 < r - 1)) =
        Finset.univ.image f := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.isLt⟩
    have hfinj : Function.Injective f := fun a b h ↦ by
      have hv := congrArg Fin.val h; exact Fin.ext hv
    rw [hbij, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]⟩

/-- Distinguished `(r - 1)`-subset $B_0 = \{r, \dots, 2r - 2\} \subseteq \mathrm{Fin}(2r - 1)$
(0-indexed counterpart of $\{r + 1, \dots, 2r - 1\}$ in `main.tex:982`). -/
def kneserB0 (r : ℕ) (hr : 2 ≤ r) : KVert r :=
  ⟨Finset.univ.filter (fun k : Fin (2 * r - 1) ↦ r ≤ k.1), by
    let f : Fin (r - 1) → Fin (2 * r - 1) := fun j ↦ ⟨r + j.1, by omega⟩
    have hbij : (Finset.univ.filter (fun k : Fin (2 * r - 1) ↦ r ≤ k.1)) =
        Finset.univ.image f := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1 - r, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp only [f]; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp only [f] at this; omega)),
      Finset.card_univ, Fintype.card_fin]⟩

/-- The unique middle colour $r - 1 \in \mathrm{Fin}(2r - 1)$ (0-indexed counterpart of colour $r$
in `main.tex:1046-1052`), disjoint from both `kneserA0` and `kneserB0`. -/
def kneserMidColor (r : ℕ) (hr : 2 ≤ r) : Fin (2 * r - 1) := ⟨r - 1, by omega⟩

@[simp] lemma mem_kneserA0_iff {r : ℕ} (hr : 2 ≤ r) (k : Fin (2 * r - 1)) :
    k ∈ (kneserA0 r hr).1 ↔ k.1 < r - 1 := by simp [kneserA0]

@[simp] lemma mem_kneserB0_iff {r : ℕ} (hr : 2 ≤ r) (k : Fin (2 * r - 1)) :
    k ∈ (kneserB0 r hr).1 ↔ r ≤ k.1 := by simp [kneserB0]

lemma disjoint_kneserA0_kneserB0 {r : ℕ} (hr : 2 ≤ r) :
    Disjoint (kneserA0 r hr).1 (kneserB0 r hr).1 :=
  Finset.disjoint_left.mpr fun k hA hB ↦ by
    rw [mem_kneserA0_iff] at hA; rw [mem_kneserB0_iff] at hB; omega

lemma kneserMissing_kneserA0_ge {r : ℕ} (hr : 2 ≤ r) {X : KVert r}
    (h : Disjoint (kneserA0 r hr).1 X.1) :
    r - 1 ≤ (kneserMissing r hr (kneserA0 r hr) X h).1 := by
  have hnot := kneserMissing_notMem_left hr h
  rw [mem_kneserA0_iff] at hnot; omega

lemma kneserMissing_kneserB0_le {r : ℕ} (hr : 2 ≤ r) {X : KVert r}
    (h : Disjoint (kneserB0 r hr).1 X.1) :
    (kneserMissing r hr (kneserB0 r hr) X h).1 ≤ r - 1 := by
  have hnot := kneserMissing_notMem_left hr h
  rw [mem_kneserB0_iff] at hnot; omega

/-- **Connectedness of $KG(2r - 1, r - 1)$**: for every `2 ≤ r`, the odd Kneser graph
`SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)` is connected. -/
theorem connected_kneserGraph_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) :
    (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)).Connected := by
  let G := SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)
  have hstep : ∀ X Y : KVert r, (X.1 \ Y.1).card = 1 → G.Reachable X Y := by
    intro X Y hdiff
    have hUnion : (X.1 ∪ Y.1).card = r := by
      rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        hdiff, Y.2]
      omega
    let Z : KVert r := ⟨Finset.univ \ (X.1 ∪ Y.1), by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hUnion]
      omega⟩
    have hXZ : G.Adj X Z := (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) X Z).mpr
      (Finset.disjoint_sdiff.mono_right
        (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left))
    have hZY : G.Adj Z Y := (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) Z Y).mpr
      (Finset.disjoint_sdiff.mono_right
        (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_right)).symm
    exact hXZ.reachable.trans hZY.reachable
  have hreach_all : ∀ k : ℕ, ∀ X Y : KVert r, (X.1 \ Y.1).card = k → G.Reachable X Y := by
    intro k
    induction k with
    | zero =>
      intro X Y h0
      have hsub : X.1 ⊆ Y.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have heq : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [X.2, Y.2]))
      subst heq; exact Reachable.refl X
    | succ m ih =>
      intro X Y hsucc
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (X.1 \ Y.1).card)
      have hYX_card : (Y.1 \ X.1).card = m + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter X.1 Y.1
        have h2 := Finset.card_sdiff_add_card_inter Y.1 X.1
        rw [Finset.inter_comm] at h2; rw [X.2] at h1; rw [Y.2] at h2; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Y.1 \ X.1).card)
      have haX : a ∈ X.1 := (Finset.mem_sdiff.mp ha).1
      have haY : a ∉ Y.1 := (Finset.mem_sdiff.mp ha).2
      have hbY : b ∈ Y.1 := (Finset.mem_sdiff.mp hb).1
      have hbX : b ∉ X.1 := (Finset.mem_sdiff.mp hb).2
      have hba : b ≠ a := fun h ↦ hbX (h ▸ haX)
      let X' : KVert r := ⟨insert b (X.1.erase a), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hbX (Finset.mem_erase.mp h).2),
          Finset.card_erase_of_mem haX, X.2]
        omega⟩
      have hXX' : (X.1 \ X'.1).card = 1 := by
        have heq : X.1 \ X'.1 = {a} := by
          ext z; simp only [X', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_singleton]
          refine ⟨fun ⟨hzX, hnot⟩ ↦ by_contra fun hza ↦ hnot (Or.inr ⟨hza, hzX⟩), fun hza ↦ ?_⟩
          subst hza; exact ⟨haX, fun h ↦ h.elim (fun h1 ↦ hba h1.symm) (fun h2 ↦ h2.1 rfl)⟩
        rw [heq, Finset.card_singleton]
      have hX'Y : (X'.1 \ Y.1).card = m := by
        have heq : X'.1 \ Y.1 = (X.1 \ Y.1).erase a := by
          ext z; simp only [X', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hza, hzX⟩, hzY⟩
            · exact absurd hbY hzY
            · exact ⟨hza, hzX, hzY⟩
          · rintro ⟨hza, hzX, hzY⟩
            exact ⟨Or.inr ⟨hza, hzX⟩, hzY⟩
        rw [heq, Finset.card_erase_of_mem ha, hsucc]; omega
      exact (hstep X X' hXX').trans (ih X' Y hX'Y)
  have : Nonempty (KVert r) := ⟨kneserA0 r hr⟩
  exact SimpleGraph.Connected.mk fun X Y ↦ hreach_all _ X Y rfl

/-- **Distance-$2$-colouring theorem for $KG(2r - 1, r - 1)$** (`main.tex:936-938`): for `2 ≤ r`,
the canonical colouring `kneserCanonicalColoring r hr` is a distance-`2`-colouring of
`SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)`. -/
theorem isDistanceEdgeColoring_two_kneserCanonicalColoring {r : ℕ} (hr : 2 ≤ r) :
    IsDistanceEdgeColoring (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)) 2
      (kneserCanonicalColoring r hr) := by
  let G := SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)
  rw [isDistanceEdgeColoring_def]
  intro e₁ e₂ hadj hceq
  rw [SimpleGraph.graphPower_adj] at hadj
  rcases hadj with ⟨hne, hdist⟩
  have hwalk : ∃ p : G.lineGraph.Walk e₁ e₂, p.length ≤ 2 := by
    have hlt : G.lineGraph.edist e₁ e₂ < ⊤ := lt_of_le_of_lt hdist (by decide)
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne
    exact ⟨p, by exact_mod_cast (hp ▸ hdist)⟩
  obtain ⟨p, hlen⟩ := hwalk
  -- Helper: adjacent edges in `L(G)` with equal canonical colour cannot exist
  have hnot_adj_same : ∀ {f₁ f₂ : G.edgeSet}, G.lineGraph.Adj f₁ f₂ →
      kneserCanonicalColoring r hr f₁ ≠ kneserCanonicalColoring r hr f₂ := by
    intro f₁ f₂ hL heq
    obtain ⟨hfne, A, hA₁, hA₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hL
    obtain ⟨B₁, hB₁⟩ := Sym2.mem_iff_exists.mp hA₁
    obtain ⟨B₂, hB₂⟩ := Sym2.mem_iff_exists.mp hA₂
    have hf₁ : f₁ = ⟨s(A, B₁), hB₁ ▸ f₁.2⟩ := Subtype.ext hB₁
    have hf₂ : f₂ = ⟨s(A, B₂), hB₂ ▸ f₂.2⟩ := Subtype.ext hB₂
    rw [hf₁, hf₂, kneserCanonicalColoring_mk hr, kneserCanonicalColoring_mk hr] at heq
    have hB12 : B₁ = B₂ :=
      (eq_kneserNeighborByColor_of_kneserMissing_eq hr _ heq).trans
        (eq_kneserNeighborByColor_of_kneserMissing_eq hr _ rfl).symm
    exact hfne (Subtype.ext (hB₁.trans (hB12 ▸ hB₂.symm)))
  cases p with
  | nil => exact hne rfl
  | @cons _ m _ h1m q =>
    cases q with
    | nil => exact hnot_adj_same h1m hceq
    | @cons _ w _ hm2 q' =>
      cases q' with
      | nil =>
        -- Length-2 walk `e₁ -- m -- e₂` in `L(G)` with middle edge `m = s(A, B)`
        obtain ⟨_, A, hA₁, hAm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h1m
        obtain ⟨_, B, hBm, hB₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hm2
        by_cases hAB : A = B
        · subst hAB
          exact hnot_adj_same (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, A, hA₁, hB₂⟩) hceq
        · have hm_eq : m.1 = s(A, B) := by
            obtain ⟨C, hC⟩ := Sym2.mem_iff_exists.mp hAm
            have hBC : B = C := (Sym2.mem_iff.mp (hC ▸ hBm)).resolve_left (Ne.symm hAB)
            exact hC.trans (hBC ▸ rfl)
          obtain ⟨X, hX⟩ := Sym2.mem_iff_exists.mp hA₁
          obtain ⟨Y, hY⟩ := Sym2.mem_iff_exists.mp hB₂
          have hdisjAB : Disjoint A.1 B.1 :=
            (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A B).mp
              (G.mem_edgeSet.mp (hm_eq ▸ m.2))
          have hdisjAX : Disjoint A.1 X.1 :=
            (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A X).mp
              (G.mem_edgeSet.mp (hX ▸ e₁.2))
          have hdisjBY : Disjoint B.1 Y.1 :=
            (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) B Y).mp
              (G.mem_edgeSet.mp (hY ▸ e₂.2))
          have he₁_eq : e₁ = ⟨s(A, X), hX ▸ e₁.2⟩ := Subtype.ext hX
          have he₂_eq : e₂ = ⟨s(B, Y), hY ▸ e₂.2⟩ := Subtype.ext hY
          rw [he₁_eq, he₂_eq, kneserCanonicalColoring_mk hr, kneserCanonicalColoring_mk hr] at hceq
          set c := kneserMissing r hr A X hdisjAX
          have hcA : c ∉ A.1 := kneserMissing_notMem_left hr hdisjAX
          have hcB : c ∉ B.1 := hceq ▸ kneserMissing_notMem_left hr hdisjBY
          have hcAB : kneserMissing r hr A B hdisjAB = c :=
            ((eq_kneserMissing_iff hr hdisjAB).mpr ⟨hcA, hcB⟩).symm
          have hXB : X = B :=
            (eq_kneserNeighborByColor_of_kneserMissing_eq hr hdisjAX rfl).trans
              (eq_kneserNeighborByColor_of_kneserMissing_eq hr hdisjAB hcAB).symm
          have hYA : Y = A :=
            (eq_kneserNeighborByColor_of_kneserMissing_eq hr hdisjBY hceq.symm).trans
              (eq_kneserNeighborByColor_of_kneserMissing_eq hr hdisjAB.symm
                ((kneserMissing_symm hr hdisjAB).trans hcAB)).symm
          exact hne (Subtype.ext (hX.trans (by rw [hXB, Sym2.eq_swap, ← hYA, ← hY])))
      | cons _ _ => simp at hlen

/-- Every odd Kneser graph $KG(2r - 1, r - 1)$ (`2 ≤ r`) with its canonical colouring is its own
distance-`2`-coloured `r`-factor. -/
theorem isDistanceColoredFFactor_kneserGraph_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) :
    IsDistanceColoredFFactor (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)) 2
      (kneserCanonicalColoring r hr) (fun _ ↦ r)
      (SimpleGraph.kneserGraph (Fin (2 * r - 1)) (r - 1)) := by
  rw [isDistanceColoredFFactor_def]
  refine ⟨(isFFactor_iff_degree).mpr ⟨le_rfl, degree_kneserGraph_two_mul_sub_one hr⟩, ?_⟩
  exact isDistanceEdgeColoring_two_kneserCanonicalColoring hr

/-- **Petersen graph witness (`r = 3`, `main.tex:939-941`)**: the Petersen graph
`KG(5, 2)` with its canonical `5`-edge-colouring is a distance-`2`-coloured `3`-factor of itself. -/
theorem petersen_isDistanceColoredFFactor :
    IsDistanceColoredFFactor (SimpleGraph.kneserGraph (Fin 5) 2) 2
      (kneserCanonicalColoring 3 (by decide)) (fun _ ↦ 3)
      (SimpleGraph.kneserGraph (Fin 5) 2) :=
  isDistanceColoredFFactor_kneserGraph_two_mul_sub_one (r := 3) (by decide)

/-- The Petersen graph `KG(5, 2)` has `10` vertices. -/
theorem card_kVert_three : Fintype.card (KVert 3) = 10 := by
  rw [SimpleGraph.card_finset_card_eq]; decide

end KneserProperties

end Papers.arxiv_2311_09042
