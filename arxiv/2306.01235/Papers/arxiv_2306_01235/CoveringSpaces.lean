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

public import Papers.arxiv_2306_01235.WeaklyLocalIso

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pseudocovering Spaces and Digital Covering Spaces (`arXiv:2306.01235`, §§1, 3–4)

Formalization of Definitions 4–5, Remark 3.1, Theorem 3.2, Proposition 3.4 `(3.8)`,
Corollary 3.5(1)–(3), and Section 4 of Sang-Eon Han, *"Pseudocovering and digital covering spaces"*
(`arXiv:2306.01235`):

- **Pseudo-$(k_0, k_1)$-covering maps (Definition 4)**: `IsPseudoCovering`,
  `isPseudoCovering_def`, `isPseudoCovering_iff`.
- **Digital $(k_0, k_1)$-covering maps (Definition 5)**: `IsDigitalCovering`,
  `isDigitalCovering_def`, `isDigitalCovering_iff`.
- **Revised pseudo-$(k_0, k_1)$-covering maps (Section 1 & Section 4)**: `IsRevisedPseudoCovering`,
  `isRevisedPseudoCovering_def`, `isRevisedPseudoCovering_iff`, `isRevisedPseudoCovering_iff_fibre`.
- **Equivalence of unrevised pseudo-coverings and digital coverings (§1)**:
  `IsDigitalCovering.isPseudoCovering`, `IsPseudoCovering.isDigitalCovering`,
  `isPseudoCovering_iff_isDigitalCovering`.
- **Equivalence of digital coverings and local digital isomorphisms (Theorem 3.2)**:
  `IsDigitalCovering.isLocalDigitalIso`, `IsLocalDigitalIso.isDigitalCovering_of_surjective`,
  `isDigitalImage_connected_iff`, `isDigitalCovering_iff_isLocalDigitalIso`.
- **Wrapping map $p : (\mathbb{Z}^+, 2) \to SC_k^{n, l}$ (Eq. `(1.1)` & Remark 3.1)**:
  `posIntLine`, `posIntPoint`, `posIntLine_connected`, `posCycleWrapMap`,
  `posCycleWrapMap_surjective`, `isWeaklyLocalDigitalIso_posCycleWrapMap`,
  `not_isLocalDigitalIso_posCycleWrapMap`, `not_isPseudoCovering_posCycleWrapMap`.
- **Refutation of `(3.8)`, Corollary 3.5(1)–(3), and Section 4 strict separation**:
  `not_exists_preimage_digitalNbhd_eq_iUnion`, `not_forall_preimage_digitalNbhd_eq_iUnion`,
  `IsPseudoCovering.surjective_and_isWeaklyLocalDigitalIso`,
  `not_forall_surjective_wlIso_imp_isPseudoCovering`,
  `not_forall_surjective_wlIso_iff_isPseudoCovering`,
  `isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso`,
  `isRevisedPseudoCovering_iff_surjective_and_isWeaklyLocalDigitalIso`,
  `isRevisedPseudoCovering_posCycleWrapMap`, `IsDigitalCovering.isRevisedPseudoCovering`,
  `exists_isRevisedPseudoCovering_not_isDigitalCovering`, `isDigitalCovering_intLine_scFourCycle`,
  `finiteFiveLine`, `finiteFiveCycleWrapMap`,
  `exists_finite_isRevisedPseudoCovering_not_isDigitalCovering`.

## Source correspondence

- `main.tex`:
  - Eq. `(1.1)` (§1): `posIntLine`, `posIntPoint`, `posIntLine_connected`, `posCycleWrapMap`,
    `posCycleWrapMap_surjective`, `isWeaklyLocalDigitalIso_posCycleWrapMap`,
    `not_isLocalDigitalIso_posCycleWrapMap`, `isRevisedPseudoCovering_posCycleWrapMap`.
  - Equivalence of Definition 4 and Definition 5 (§1): `IsDigitalCovering.isPseudoCovering`,
    `IsPseudoCovering.isDigitalCovering`, `isPseudoCovering_iff_isDigitalCovering`.
  - Definition 4 (§3): `IsPseudoCovering`, `isPseudoCovering_def`, `isPseudoCovering_iff`.
  - Remark 3.1 (§3): `not_isPseudoCovering_posCycleWrapMap`.
  - Definition 5 (§3): `IsDigitalCovering`, `isDigitalCovering_def`, `isDigitalCovering_iff`.
  - Theorem 3.2 (§3): `IsDigitalCovering.isLocalDigitalIso`,
    `IsLocalDigitalIso.isDigitalCovering_of_surjective`, `isDigitalImage_connected_iff`,
    `isDigitalCovering_iff_isLocalDigitalIso`.
  - Proposition 3.4 `(3.8)` (§3): `not_exists_preimage_digitalNbhd_eq_iUnion`,
    `not_forall_preimage_digitalNbhd_eq_iUnion`.
  - Corollary 3.5(1)–(3) (§3): `IsPseudoCovering.surjective_and_isWeaklyLocalDigitalIso`,
    `not_forall_surjective_wlIso_imp_isPseudoCovering`,
    `not_forall_surjective_wlIso_iff_isPseudoCovering`,
    `isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso`.
  - Section 4 Summary (§4): `IsRevisedPseudoCovering`,
    `isRevisedPseudoCovering_iff_surjective_and_isWeaklyLocalDigitalIso`,
    `IsDigitalCovering.isRevisedPseudoCovering`,
    `exists_isRevisedPseudoCovering_not_isDigitalCovering`,
    `exists_finite_isRevisedPseudoCovering_not_isDigitalCovering`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2306_01235

/-! ### 1. Pseudo-Covering, Digital Covering, and Revised Pseudo-Covering Maps -/

/-- **Definition 4**: A surjection `p : E.carrier → B.carrier` between digital images is a
**pseudo-$(k_0, k_1)$-covering map** if for every `b ∈ B`, there exist an index type `M` and a
family `e : M → E.carrier` in `p ⁻¹' {b}` such that:
1. `p ⁻¹' digitalNbhd B b = ⋃ i : M, digitalNbhd E (e i)`;
2. `digitalNbhd E (e i)` and `digitalNbhd E (e j)` are disjoint for all `i ≠ j`; and
3. for every `i : M`, the restriction `digitalNbhd E (e i) → digitalNbhd B b` of `p` is a
   $WL$-$(k_0, k_1)$-isomorphism. -/
def IsPseudoCovering (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) : Prop :=
  Function.Surjective p ∧
    ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
      (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
      p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
      (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
      ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
        IsGraphWeaklyLocalDigitalIso
          (E.graph.induce (digitalNbhd E (e i)))
          (B.graph.induce (digitalNbhd B b))
          (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b))

/-- Definitional unfolding of `IsPseudoCovering`. -/
lemma isPseudoCovering_def (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) :
    IsPseudoCovering E B p =
      (Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
          p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
            IsGraphWeaklyLocalDigitalIso
              (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B b))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b))) :=
  rfl

/-- Logical characterization of `IsPseudoCovering`. -/
@[simp, grind =]
lemma isPseudoCovering_iff {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} :
    IsPseudoCovering E B p ↔
      Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
          p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
            IsGraphWeaklyLocalDigitalIso
              (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B b))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b)) :=
  Iff.rfl

/-- **Definition 5**: A surjection `p : E.carrier → B.carrier` between digital images is a
**digital $(k_0, k_1)$-covering map** if for every `b ∈ B`, conditions (1) and (2) of Definition 4
hold and for every `i : M`, the restriction `digitalNbhd E (e i) → digitalNbhd B (p (e i))` of
`p` is a $(k_0, k_1)$-isomorphism. -/
def IsDigitalCovering (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) : Prop :=
  Function.Surjective p ∧
    ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
      (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
      p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
      (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
      ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))),
        _root_.SimpleGraph.Digital.IsDigitalIso (E.graph.induce (digitalNbhd E (e i)))
          (B.graph.induce (digitalNbhd B (p (e i))))
          (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))))

/-- Definitional unfolding of `IsDigitalCovering`. -/
lemma isDigitalCovering_def (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) :
    IsDigitalCovering E B p =
      (Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
          p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))),
            _root_.SimpleGraph.Digital.IsDigitalIso (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B (p (e i))))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))))) :=
  rfl

/-- Logical characterization of `IsDigitalCovering`. -/
@[simp, grind =]
lemma isDigitalCovering_iff {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} :
    IsDigitalCovering E B p ↔
      Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
          p ⁻¹' digitalNbhd B b = (⋃ i : M, digitalNbhd E (e i)) ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))),
            _root_.SimpleGraph.Digital.IsDigitalIso (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B (p (e i))))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B (p (e i)))) :=
  Iff.rfl

/-- **Revised pseudo-$(k_0, k_1)$-covering map (Section 1 & Section 4)**: obtained from Definition 4
by replacing the equality `p ⁻¹' N_{k_1}(b, 1) = ⋃ i, N_{k_0}(e_i, 1)` over the fibre `p ⁻¹' {b}`
with the inclusion `⋃ i, N_{k_0}(e_i, 1) ⊆ p ⁻¹' N_{k_1}(b, 1)` of `(3.9)`. -/
def IsRevisedPseudoCovering (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) : Prop :=
  Function.Surjective p ∧
    ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
      Set.range e = p ⁻¹' {b} ∧
      (⋃ i : M, digitalNbhd E (e i)) ⊆ p ⁻¹' digitalNbhd B b ∧
      (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
      ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
        IsGraphWeaklyLocalDigitalIso
          (E.graph.induce (digitalNbhd E (e i)))
          (B.graph.induce (digitalNbhd B b))
          (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b))

/-- Definitional unfolding of `IsRevisedPseudoCovering`. -/
lemma isRevisedPseudoCovering_def (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) :
    IsRevisedPseudoCovering E B p =
      (Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          Set.range e = p ⁻¹' {b} ∧
          (⋃ i : M, digitalNbhd E (e i)) ⊆ p ⁻¹' digitalNbhd B b ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
            IsGraphWeaklyLocalDigitalIso
              (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B b))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b))) :=
  rfl

/-- Logical characterization of `IsRevisedPseudoCovering`. -/
@[simp, grind =]
lemma isRevisedPseudoCovering_iff {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} :
    IsRevisedPseudoCovering E B p ↔
      Function.Surjective p ∧
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          Set.range e = p ⁻¹' {b} ∧
          (⋃ i : M, digitalNbhd E (e i)) ⊆ p ⁻¹' digitalNbhd B b ∧
          (∀ i j : M, i ≠ j → Disjoint (digitalNbhd E (e i)) (digitalNbhd E (e j))) ∧
          ∀ i : M, ∃ hm : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b),
            IsGraphWeaklyLocalDigitalIso
              (E.graph.induce (digitalNbhd E (e i)))
              (B.graph.induce (digitalNbhd B b))
              (hm.restrict p (digitalNbhd E (e i)) (digitalNbhd B b)) :=
  Iff.rfl

/-- Fibre-indexed characterization of `IsRevisedPseudoCovering` directly over `e ∈ p ⁻¹' {b}`. -/
theorem isRevisedPseudoCovering_iff_fibre (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) :
    IsRevisedPseudoCovering E B p ↔
      Function.Surjective p ∧
        ∀ b : B.carrier,
          (⋃ e ∈ p ⁻¹' {b}, digitalNbhd E e) ⊆ p ⁻¹' digitalNbhd B b ∧
          (∀ e₁ ∈ p ⁻¹' {b}, ∀ e₂ ∈ p ⁻¹' {b}, e₁ ≠ e₂ →
            Disjoint (digitalNbhd E e₁) (digitalNbhd E e₂)) ∧
          ∀ e ∈ p ⁻¹' {b}, ∃ hm : Set.MapsTo p (digitalNbhd E e) (digitalNbhd B b),
            IsGraphWeaklyLocalDigitalIso
              (E.graph.induce (digitalNbhd E e))
              (B.graph.induce (digitalNbhd B b))
              (hm.restrict p (digitalNbhd E e) (digitalNbhd B b)) := by
  rw [isRevisedPseudoCovering_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
  constructor
  · rintro ⟨M, e, hrange, hsub, hdisj, hwl⟩
    refine ⟨?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, fun x hx ↦ ?_⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
      rw [← hrange] at hy
      rcases hy with ⟨i, rfl⟩
      exact hsub (Set.mem_iUnion.mpr ⟨i, hxy⟩)
    · rw [← hrange] at he₁ he₂
      rcases he₁ with ⟨i, rfl⟩
      rcases he₂ with ⟨j, rfl⟩
      exact hdisj i j (fun hij ↦ hne (congrArg e hij))
    · rw [← hrange] at hx
      rcases hx with ⟨i, rfl⟩
      exact hwl i
  · rintro ⟨hsub, hdisj, hwl⟩
    refine ⟨↥(p ⁻¹' {b}), Subtype.val, Subtype.range_coe, ?_, ?_, ?_⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨y, hy⟩, hxy⟩
      exact hsub (Set.mem_iUnion₂.mpr ⟨y, hy, hxy⟩)
    · intro e₁ e₂ hne
      exact hdisj e₁.1 e₁.2 e₂.1 e₂.2 (Subtype.coe_ne_coe.mpr hne)
    · intro e
      exact hwl e.1 e.2

/-! ### 2. Equivalence of Unrevised Definition 4 and Definition 5, and Theorem 3.2 -/

private lemma isDigitalIso_image_of_restrict {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {p : V → W} {S : Set V} {T : Set W}
    (hm : Set.MapsTo p S T)
    (hiso : _root_.SimpleGraph.Digital.IsDigitalIso (G₁.induce S) (G₂.induce T) (hm.restrict p S
      T)) :
    _root_.SimpleGraph.Digital.IsDigitalIso (G₁.induce S) (G₂.induce (p '' S))
      ((Set.mapsTo_image p S).restrict p S (p '' S)) := by
  obtain ⟨⟨hinj, _⟩, hadj⟩ := SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hiso
  rw [SimpleGraph.Digital.IsDigitalIso,
    SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_, ?_⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hadj ⟨u, hu⟩ ⟨v, hv⟩⟩
  · have hpuv : p u = p v := congrArg Subtype.val huv
    exact hinj (Subtype.ext hpuv)
  · rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Every digital $(k_0, k_1)$-covering map (Definition 5) is a pseudo-$(k_0, k_1)$-covering map
(Definition 4). -/
theorem IsDigitalCovering.isPseudoCovering {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsDigitalCovering E B p) :
    IsPseudoCovering E B p := by
  rw [isDigitalCovering_iff] at hp
  rw [isPseudoCovering_iff]
  refine ⟨hp.1, fun b ↦ ?_⟩
  obtain ⟨M, e, heb, hunion, hdisj, hiso⟩ := hp.2 b
  refine ⟨M, e, heb, hunion, hdisj, fun i ↦ ?_⟩
  obtain ⟨hm, hi⟩ := hiso i
  have hpe : p (e i) = b := heb i
  have hm' : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B b) := hpe ▸ hm
  have hi' : _root_.SimpleGraph.Digital.IsDigitalIso (E.graph.induce (digitalNbhd E (e i)))
      (B.graph.induce (digitalNbhd B b))
      (hm'.restrict p (digitalNbhd E (e i)) (digitalNbhd B b)) := by
    subst hpe
    exact hi
  exact ⟨hm', (isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff_isDigitalIso hm').mpr
    (isDigitalIso_image_of_restrict hm' hi')⟩

/-- Every unrevised pseudo-$(k_0, k_1)$-covering map (Definition 4) is a digital
$(k_0, k_1)$-covering map (Definition 5) (Section 1 / Pakdaman Theorem 3.3). -/
theorem IsPseudoCovering.isDigitalCovering {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsPseudoCovering E B p) :
    IsDigitalCovering E B p := by
  rw [isPseudoCovering_iff] at hp
  rw [isDigitalCovering_iff]
  refine ⟨hp.1, fun b ↦ ?_⟩
  obtain ⟨M, e, heb, hunion, hdisj, hwl⟩ := hp.2 b
  refine ⟨M, e, heb, hunion, hdisj, fun i ↦ ?_⟩
  obtain ⟨hm, hi⟩ := hwl i
  obtain ⟨hinj, hadj⟩ := (isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff hm).mp hi
  have hpe : p (e i) = b := heb i
  have hm' : Set.MapsTo p (digitalNbhd E (e i)) (digitalNbhd B (p (e i))) :=
    fun x hx ↦ hpe.symm ▸ hm hx
  refine ⟨hm', SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mpr
    ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_, ?_⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm⟩⟩
  · exact Subtype.ext (hinj hu hv (congrArg Subtype.val huv))
  · rintro ⟨b', hb'⟩
    rw [hpe] at hb'
    rcases mem_digitalNbhd_iff.mp hb' with rfl | hadjbb'
    · exact ⟨⟨e i, self_mem_digitalNbhd E (e i)⟩, Subtype.ext hpe⟩
    · have hmem : e i ∈ p ⁻¹' digitalNbhd B b' :=
        mem_digitalNbhd_iff.mpr (Or.inr (hpe ▸ hadjbb'.symm))
      obtain ⟨M', e', heb', hunion', _, _⟩ := hp.2 b'
      rw [hunion', Set.mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨⟨e' j, digitalNbhd_symm.mp hj⟩, Subtype.ext (heb' j)⟩

/-- Unrevised pseudo-$(k_0, k_1)$-covering maps (Definition 4) coincide with digital
$(k_0, k_1)$-covering maps (Definition 5). -/
theorem isPseudoCovering_iff_isDigitalCovering (E B : DigitalTopology.DigitalImage)
    (p : E.carrier → B.carrier) :
    IsPseudoCovering E B p ↔ IsDigitalCovering E B p :=
  ⟨IsPseudoCovering.isDigitalCovering, IsDigitalCovering.isPseudoCovering⟩

/-- Every digital $(k_0, k_1)$-covering map is a local $(k_0, k_1)$-isomorphism. -/
theorem IsDigitalCovering.isLocalDigitalIso {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsDigitalCovering E B p) :
    IsLocalDigitalIso E B p := by
  rw [isDigitalCovering_iff] at hp
  rw [isLocalDigitalIso_iff_induce]
  intro x
  obtain ⟨M, e, heb, hunion, _, hiso⟩ := hp.2 (p x)
  have hx : x ∈ p ⁻¹' digitalNbhd B (p x) := self_mem_digitalNbhd B (p x)
  rw [hunion, Set.mem_iUnion] at hx
  obtain ⟨i, hxi⟩ := hx
  obtain ⟨hm, hi⟩ := hiso i
  obtain ⟨⟨hinj, _⟩, _⟩ := SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hi
  have hxe : x = e i := by
    have hsub := hinj (a₁ := ⟨x, hxi⟩) (a₂ := ⟨e i, self_mem_digitalNbhd E (e i)⟩)
      (Subtype.ext (heb i).symm)
    exact congrArg Subtype.val hsub
  subst hxe
  exact ⟨hm, hi⟩

/-- Every surjective local $(k_0, k_1)$-isomorphism is a digital $(k_0, k_1)$-covering map. -/
theorem IsLocalDigitalIso.isDigitalCovering_of_surjective
    {E B : DigitalTopology.DigitalImage} {p : E.carrier → B.carrier}
    (hp : IsLocalDigitalIso E B p) (hsurj : Function.Surjective p) :
    IsDigitalCovering E B p := by
  rw [isDigitalCovering_iff]
  refine ⟨hsurj, fun b ↦ ⟨↥(p ⁻¹' {b}), Subtype.val, fun e ↦ e.2, ?_, ?_, ?_⟩⟩
  · rw [hp.preimage_digitalNbhd b]
    ext x
    simp
  · intro e₁ e₂ hne
    exact hp.disjoint_digitalNbhd (Subtype.coe_ne_coe.mpr hne) (e₁.2.trans e₂.2.symm)
  · intro e
    exact (isLocalDigitalIso_iff_induce E B p).mp hp e.1

/-- Characterization of `X.graph.Connected` in terms of `SimpleGraph.IsDigitalConnected` and
nonemptiness of `X.carrier`. -/
theorem isDigitalImage_connected_iff (X : DigitalTopology.DigitalImage) :
    X.graph.Connected ↔ X.graph.IsDigitalConnected ∧ Nonempty X.carrier := by
  rw [SimpleGraph.isDigitalConnected_iff_preconnected]
  exact ⟨fun h ↦ ⟨h.preconnected, h.nonempty⟩, fun ⟨hp, hn⟩ ↦ ⟨hp⟩⟩

/-- **Theorem 3.2**: When `(E, k₀)` and `(B, k₁)` are $k_0$- and $k_1$-connected digital images,
a map `p : E.carrier → B.carrier` is a digital $(k_0, k_1)$-covering map if and only if it is a
local $(k_0, k_1)$-isomorphism. -/
theorem isDigitalCovering_iff_isLocalDigitalIso {E B : DigitalTopology.DigitalImage}
    (hE : E.graph.Connected) (hB : B.graph.Connected) (p : E.carrier → B.carrier) :
    IsDigitalCovering E B p ↔ IsLocalDigitalIso E B p := by
  refine ⟨IsDigitalCovering.isLocalDigitalIso, fun hp ↦ ?_⟩
  have hne : Nonempty E.carrier := hE.nonempty
  exact hp.isDigitalCovering_of_surjective (hp.surjective hB)

/-! ### 3. Wrapping Map $p : (\mathbb{Z}^+, 2) \to SC_k^{n, l}$ (`(1.1)`) and Remark 3.1 -/

/-- The nonnegative integer line digital image $(\mathbb{Z}^+, 2) = (\mathbb{Z}^+, k(1, 1))$
with $\mathbb{Z}^+ := \{t \in \mathbb{Z} \mid t \ge 0\}$. -/
def posIntLine : DigitalTopology.DigitalImage where
  dim := 1
  dim_pos := Nat.one_pos
  adjParam := 1
  adjParam_pos := le_rfl
  adjParam_le := le_rfl
  carrier := {p : Fin 1 → ℤ | 0 ≤ p 0}

/-- Definitional unfolding of `posIntLine`. -/
lemma posIntLine_def :
    posIntLine = ⟨1, Nat.one_pos, 1, le_rfl, le_rfl, {p : Fin 1 → ℤ | 0 ≤ p 0}⟩ :=
  rfl

/-- The adjacency number of `posIntLine` is $k(1, 1) = 2$. -/
@[simp, grind =]
lemma posIntLine_adjNum : posIntLine.adjNum = 2 :=
  rfl

/-- Canonical point `n ∈ ℕ` in `posIntLine.carrier`. -/
def posIntPoint (n : ℕ) : posIntLine.carrier :=
  ⟨fun _ ↦ (n : ℤ), Int.natCast_nonneg n⟩

/-- Definitional unfolding of `posIntPoint`. -/
lemma posIntPoint_def (n : ℕ) :
    posIntPoint n = ⟨fun _ ↦ (n : ℤ), Int.natCast_nonneg n⟩ :=
  rfl

/-- Injectivity of `posIntPoint`. -/
@[simp]
lemma posIntPoint_inj {m n : ℕ} : posIntPoint m = posIntPoint n ↔ m = n := by
  constructor
  · intro h
    have h0 := congrFun (congrArg Subtype.val h) ⟨0, Nat.one_pos⟩
    simp only [posIntPoint_def] at h0
    omega
  · rintro rfl
    rfl

/-- Every point of `posIntLine.carrier` is `posIntPoint n` for some `n : ℕ`. -/
lemma posIntLine_eq_posIntPoint (x : posIntLine.carrier) : ∃ n : ℕ, x = posIntPoint n := by
  refine ⟨(x.1 ⟨0, Nat.one_pos⟩).natAbs, Subtype.ext (funext fun i ↦ ?_)⟩
  rw [Fin.eq_zero i]
  have hx : 0 ≤ x.1 ⟨0, Nat.one_pos⟩ := x.2
  simp only [posIntPoint_def]
  rw [show (0 : Fin 1) = ⟨0, Nat.one_pos⟩ from rfl]
  exact (Int.natAbs_of_nonneg hx).symm

/-- Adjacency characterization in `posIntLine`: `m` and `n` are $2$-adjacent iff `|m - n| = 1`. -/
@[grind =]
lemma posIntLine_adj_posIntPoint (m n : ℕ) :
    posIntLine.graph.Adj (posIntPoint m) (posIntPoint n) ↔ m + 1 = n ∨ n + 1 = m := by
  rw [DigitalTopology.DigitalImage.graph_adj_iff]
  dsimp only [posIntLine]
  rw [SimpleGraph.digitalGridGraph_one, SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one,
    abs_eq (by decide : (0 : ℤ) ≤ 1)]
  simp only [posIntPoint_def]
  omega

private lemma posIntLine_reach_zero (n : ℕ) :
    posIntLine.graph.Reachable (posIntPoint 0) (posIntPoint n) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    exact ih.trans ((posIntLine_adj_posIntPoint k (k + 1)).mpr (Or.inl rfl)).reachable

/-- The digital image $(\mathbb{Z}^+, 2)$ (`posIntLine`) is connected. -/
theorem posIntLine_connected : posIntLine.graph.Connected := by
  have : Nonempty posIntLine.carrier := ⟨posIntPoint 0⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨m, rfl⟩ := posIntLine_eq_posIntPoint x
  obtain ⟨n, rfl⟩ := posIntLine_eq_posIntPoint y
  exact (posIntLine_reach_zero m).symm.trans (posIntLine_reach_zero n)

/-- Unit digital neighborhood of `0` in `posIntLine`: $N_2(0, 1) = \{0, 1\}$. -/
theorem posIntLine_digitalNbhd_zero :
    digitalNbhd posIntLine (posIntPoint 0) = {posIntPoint 0, posIntPoint 1} := by
  ext x
  obtain ⟨n, rfl⟩ := posIntLine_eq_posIntPoint x
  simp only [mem_digitalNbhd_iff, posIntPoint_inj, posIntLine_adj_posIntPoint,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Unit digital neighborhood of `n + 1` in `posIntLine`:
$N_2(n + 1, 1) = \{n, n + 1, n + 2\}$. -/
theorem posIntLine_digitalNbhd_succ (n : ℕ) :
    digitalNbhd posIntLine (posIntPoint (n + 1)) =
      {posIntPoint n, posIntPoint (n + 1), posIntPoint (n + 2)} := by
  ext x
  obtain ⟨k, rfl⟩ := posIntLine_eq_posIntPoint x
  simp only [mem_digitalNbhd_iff, posIntPoint_inj, posIntLine_adj_posIntPoint,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- **Equation `(1.1)`**: The wrapping map $p : (\mathbb{Z}^+, 2) \to SC_k^{n, l} :=
(c_i)_{i \in [0, l-1]_{\mathbb{Z}}}$ defined by $p(t) = c_{t \bmod l}$ for $t \in \mathbb{Z}^+$. -/
def posCycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hl : 4 ≤ l) (c : Fin l → (Fin n → ℤ)) :
    posIntLine.carrier → (scCurveImage hn ht1 htn c).carrier :=
  fun x ↦ ⟨c ⟨(x.1 ⟨0, Nat.one_pos⟩).natAbs % l, Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩⟩

/-- Definitional unfolding of `posCycleWrapMap`. -/
lemma posCycleWrapMap_def {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hl : 4 ≤ l) (c : Fin l → (Fin n → ℤ)) :
    posCycleWrapMap hn ht1 htn hl c =
      fun x ↦ ⟨c ⟨(x.1 ⟨0, Nat.one_pos⟩).natAbs % l, Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩⟩ :=
  rfl

/-- Evaluation of `posCycleWrapMap` on `posIntPoint m`: $p(m) = c_{m \bmod l}$. -/
@[simp, grind =]
lemma posCycleWrapMap_posIntPoint {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hl : 4 ≤ l) (c : Fin l → (Fin n → ℤ)) (m : ℕ) :
    posCycleWrapMap hn ht1 htn hl c (posIntPoint m) =
      ⟨c ⟨m % l, Nat.mod_lt _ (by omega)⟩, ⟨_, rfl⟩⟩ :=
  rfl

/-- The wrapping map `posCycleWrapMap` of `(1.1)` is surjective. -/
theorem posCycleWrapMap_surjective {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hl : 4 ≤ l) (c : Fin l → (Fin n → ℤ)) :
    Function.Surjective (posCycleWrapMap hn ht1 htn hl c) := by
  rintro ⟨_, k, rfl⟩
  refine ⟨posIntPoint k.val, Subtype.ext ?_⟩
  simp only [posCycleWrapMap_posIntPoint, Nat.mod_eq_of_lt k.isLt, Fin.eta]
  rfl

private lemma posCycleWrapMap_eq_cycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) (c : Fin l → (Fin n → ℤ)) (m : ℕ) :
    let _ : NeZero l := ⟨by omega⟩
    posCycleWrapMap hn ht1 htn hl c (posIntPoint m) = SimpleGraph.cycleWrapMap c (m : ℤ) := by
  have : NeZero l := ⟨by omega⟩
  apply Subtype.ext
  rw [SimpleGraph.cycleWrapMap_apply]
  congr 1

private lemma int_mem_intLineGraph_nbhd {m k : ℕ}
    (hk : posIntPoint k ∈ digitalNbhd posIntLine (posIntPoint m)) :
    (k : ℤ) ∈ SimpleGraph.intLineGraph.digitalNeighborhood (m : ℤ) 1 := by
  rw [mem_digitalNbhd_iff, posIntPoint_inj, posIntLine_adj_posIntPoint] at hk
  rw [SimpleGraph.digitalNeighborhood_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    SimpleGraph.intLineGraph_adj, abs_eq (by decide : (0 : ℤ) ≤ 1)]
  omega

/-- The wrapping map `posCycleWrapMap` of `(1.1)` is a weakly local $(2, k)$-isomorphism. -/
theorem isWeaklyLocalDigitalIso_posCycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    IsWeaklyLocalDigitalIso posIntLine (scCurveImage hn ht1 htn c)
      (posCycleWrapMap hn ht1 htn hl c) := by
  have : NeZero l := ⟨by omega⟩
  have hloc := SimpleGraph.isLocalDigitalIso_cycleWrapMap hl hc
  rw [isWeaklyLocalDigitalIso_iff]
  intro x
  obtain ⟨m, rfl⟩ := posIntLine_eq_posIntPoint x
  refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ ?_⟩
  · obtain ⟨k₁, rfl⟩ := posIntLine_eq_posIntPoint u
    obtain ⟨k₂, rfl⟩ := posIntLine_eq_posIntPoint v
    rw [posCycleWrapMap_eq_cycleWrapMap hn ht1 htn hl c k₁,
      posCycleWrapMap_eq_cycleWrapMap hn ht1 htn hl c k₂] at huv
    have hk := (hloc (m : ℤ)).1.injOn
      (int_mem_intLineGraph_nbhd hu) (int_mem_intLineGraph_nbhd hv) huv
    exact congrArg posIntPoint (Int.ofNat.inj hk)
  · obtain ⟨k₁, rfl⟩ := posIntLine_eq_posIntPoint u
    obtain ⟨k₂, rfl⟩ := posIntLine_eq_posIntPoint v
    change ((SimpleGraph.digitalGridGraph n t).induce (Set.range c)).Adj
        (posCycleWrapMap hn ht1 htn hl c (posIntPoint k₁))
        (posCycleWrapMap hn ht1 htn hl c (posIntPoint k₂)) ↔
      posIntLine.graph.Adj (posIntPoint k₁) (posIntPoint k₂)
    rw [posCycleWrapMap_eq_cycleWrapMap hn ht1 htn hl c k₁,
      posCycleWrapMap_eq_cycleWrapMap hn ht1 htn hl c k₂,
      (hloc (m : ℤ)).2 (int_mem_intLineGraph_nbhd hu) (int_mem_intLineGraph_nbhd hv),
      SimpleGraph.intLineGraph_adj, posIntLine_adj_posIntPoint,
      abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega

private lemma scCurveImage_adj_zero_last {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    (scCurveImage hn ht1 htn c).graph.Adj
      ⟨c ⟨0, by omega⟩, ⟨_, rfl⟩⟩ ⟨c ⟨l - 1, by omega⟩, ⟨_, rfl⟩⟩ := by
  change (SimpleGraph.digitalGridGraph n t).Adj (c ⟨0, by omega⟩) (c ⟨l - 1, by omega⟩)
  rw [hc.2.2, cycleGraph_adj_iff_int_mod hl]
  left
  have hsub : ((0 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) = 1 - (l : ℤ) := by omega
  rw [hsub]
  simp [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < l)]

/-- The wrapping map `posCycleWrapMap` of `(1.1)` is not a local $(2, k)$-isomorphism (at
$0 \in \mathbb{Z}^+$, $p(N_2(0, 1)) = \{c_0, c_1\}$ omits $c_{l-1} \in N_k(c_0, 1)$). -/
theorem not_isLocalDigitalIso_posCycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    ¬ IsLocalDigitalIso posIntLine (scCurveImage hn ht1 htn c)
      (posCycleWrapMap hn ht1 htn hl c) := by
  intro hloc
  let bLast : (scCurveImage hn ht1 htn c).carrier := ⟨c ⟨l - 1, by omega⟩, ⟨_, rfl⟩⟩
  have hbMem : bLast ∈ digitalNbhd (scCurveImage hn ht1 htn c)
      (posCycleWrapMap hn ht1 htn hl c (posIntPoint 0)) := by
    rw [mem_digitalNbhd_iff]
    right
    have hp0 : posCycleWrapMap hn ht1 htn hl c (posIntPoint 0) =
        ⟨c ⟨0, by omega⟩, ⟨_, rfl⟩⟩ := by
      ext
      simp [posCycleWrapMap_posIntPoint, Nat.zero_mod]
    rw [hp0]
    exact scCurveImage_adj_zero_last hn ht1 htn hl hc
  obtain ⟨u, hu, huEq⟩ := (isLocalDigitalIso_iff.mp hloc (posIntPoint 0)).1.surjOn hbMem
  rw [posIntLine_digitalNbhd_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · have hidx : (⟨0 % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
      hc.2.1 (congrArg Subtype.val huEq)
    have hval := congrArg Fin.val hidx
    simp at hval
    omega
  · have hidx : (⟨1 % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
      hc.2.1 (congrArg Subtype.val huEq)
    have hval := congrArg Fin.val hidx
    simp [Nat.mod_eq_of_lt (by omega : 1 < l)] at hval
    omega

/-- **Remark 3.1**: The map $p : (\mathbb{Z}^+, 2) \to SC_k^{n, l}$ ($l \ge 4$) in `(1.1)` is not a
pseudo-$(2, k)$-covering map (condition (1) of Definition 4 fails at $b = c_{l - 1}$ because
$0 \in p^{-1}(N_k(c_{l-1}, 1))$ lies in no $N_2(e, 1)$ with $e \in p^{-1}(\{c_{l-1}\})$). -/
theorem not_isPseudoCovering_posCycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    ¬ IsPseudoCovering posIntLine (scCurveImage hn ht1 htn c)
      (posCycleWrapMap hn ht1 htn hl c) := by
  intro hp
  rw [isPseudoCovering_iff] at hp
  let bLast : (scCurveImage hn ht1 htn c).carrier := ⟨c ⟨l - 1, by omega⟩, ⟨_, rfl⟩⟩
  obtain ⟨M, e, heb, hunion, _, _⟩ := hp.2 bLast
  have h0Mem : posIntPoint 0 ∈ posCycleWrapMap hn ht1 htn hl c ⁻¹'
      digitalNbhd (scCurveImage hn ht1 htn c) bLast := by
    rw [Set.mem_preimage, mem_digitalNbhd_iff]
    right
    have hp0 : posCycleWrapMap hn ht1 htn hl c (posIntPoint 0) =
        ⟨c ⟨0, by omega⟩, ⟨_, rfl⟩⟩ := by
      ext
      simp [posCycleWrapMap_posIntPoint, Nat.zero_mod]
    rw [hp0]
    exact (scCurveImage_adj_zero_last hn ht1 htn hl hc).symm
  rw [hunion, Set.mem_iUnion] at h0Mem
  obtain ⟨i, hi⟩ := h0Mem
  have hei : e i ∈ digitalNbhd posIntLine (posIntPoint 0) := digitalNbhd_symm.mp hi
  rw [posIntLine_digitalNbhd_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hei
  have hpe : posCycleWrapMap hn ht1 htn hl c (e i) = bLast := heb i
  rcases hei with h0 | h1
  · rw [h0] at hpe
    have hidx : (⟨0 % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
      hc.2.1 (congrArg Subtype.val hpe)
    have hval := congrArg Fin.val hidx
    simp at hval
    omega
  · rw [h1] at hpe
    have hidx : (⟨1 % l, Nat.mod_lt _ (by omega)⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
      hc.2.1 (congrArg Subtype.val hpe)
    have hval := congrArg Fin.val hidx
    simp [Nat.mod_eq_of_lt (by omega : 1 < l)] at hval
    omega

/-! ### 4. Proposition 3.4 `(3.8)`, Corollary 3.5(1)–(3), and Section 4 Separation -/

/-- **Proposition 3.4 `(3.8)` refutation (existential fibre-indexing form)**: there exist connected
digital images `E, B`, a $WL$-isomorphic surjection `p : E.carrier → B.carrier`, and `b ∈ B` such
that no family `(e_i)_{i ∈ M}` in `p ⁻¹' {b}` satisfies
`p ⁻¹' digitalNbhd B b = ⋃ i : M, digitalNbhd E (e i)`. -/
theorem not_exists_preimage_digitalNbhd_eq_iUnion :
    ¬ ∀ (E B : DigitalTopology.DigitalImage),
      E.graph.Connected → B.graph.Connected →
      ∀ (p : E.carrier → B.carrier),
        Function.Surjective p → IsWeaklyLocalDigitalIso E B p →
        ∀ b : B.carrier, ∃ (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) ∧
          p ⁻¹' digitalNbhd B b = ⋃ i : M, digitalNbhd E (e i) := by
  intro hall
  let c₄ := DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
  have hc₄ := DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)
  let B₄ := scCurveImage (by decide) le_rfl (by decide) c₄
  let p₄ := posCycleWrapMap (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) c₄
  have hB₄ : B₄.graph.Connected := scCurveImage_connected (by decide) le_rfl (by decide) hc₄
  have hsurj : Function.Surjective p₄ :=
    posCycleWrapMap_surjective (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) c₄
  have hwl : IsWeaklyLocalDigitalIso posIntLine B₄ p₄ :=
    isWeaklyLocalDigitalIso_posCycleWrapMap (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄
  let bLast : B₄.carrier := ⟨c₄ ⟨3, by decide⟩, ⟨_, rfl⟩⟩
  obtain ⟨M, e, heb, hunion⟩ := hall posIntLine B₄ posIntLine_connected hB₄ p₄ hsurj hwl bLast
  have h0Mem : posIntPoint 0 ∈ p₄ ⁻¹' digitalNbhd B₄ bLast := by
    rw [Set.mem_preimage, mem_digitalNbhd_iff]
    right
    have hp0 : p₄ (posIntPoint 0) = ⟨c₄ ⟨0, by decide⟩, ⟨_, rfl⟩⟩ := by
      ext
      simp [p₄, posCycleWrapMap_posIntPoint]
    rw [hp0]
    exact (scCurveImage_adj_zero_last (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄).symm
  rw [hunion, Set.mem_iUnion] at h0Mem
  obtain ⟨i, hi⟩ := h0Mem
  have hei : e i ∈ digitalNbhd posIntLine (posIntPoint 0) := digitalNbhd_symm.mp hi
  rw [posIntLine_digitalNbhd_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hei
  have hpe : p₄ (e i) = bLast := heb i
  rcases hei with h0 | h1
  · rw [h0] at hpe
    have hidx : (⟨0 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨3, by decide⟩ :=
      hc₄.2.1 (congrArg Subtype.val hpe)
    have hval := congrArg Fin.val hidx
    simp at hval
  · rw [h1] at hpe
    have hidx : (⟨1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨3, by decide⟩ :=
      hc₄.2.1 (congrArg Subtype.val hpe)
    have hval := congrArg Fin.val hidx
    simp at hval

/-- **Proposition 3.4 `(3.8)` refutation (arbitrary fibre-indexing form)**: the identity
`p ⁻¹' digitalNbhd B b = ⋃ i : M, digitalNbhd E (e i)` fails in general for $WL$-isomorphic
surjections. -/
theorem not_forall_preimage_digitalNbhd_eq_iUnion :
    ¬ ∀ (E B : DigitalTopology.DigitalImage),
      E.graph.Connected → B.graph.Connected →
      ∀ (p : E.carrier → B.carrier),
        Function.Surjective p → IsWeaklyLocalDigitalIso E B p →
        ∀ (b : B.carrier) (M : Type) (e : M → E.carrier),
          (∀ i : M, e i ∈ p ⁻¹' {b}) →
          p ⁻¹' digitalNbhd B b = ⋃ i : M, digitalNbhd E (e i) := by
  intro hall
  apply not_exists_preimage_digitalNbhd_eq_iUnion
  intro E B hE hB p hsurj hwl b
  exact ⟨↥(p ⁻¹' {b}), Subtype.val, fun e ↦ e.2,
    hall E B hE hB p hsurj hwl b ↥(p ⁻¹' {b}) Subtype.val fun e ↦ e.2⟩

/-- **Corollary 3.5(2) (forward part)**: Every pseudo-$(k_0, k_1)$-covering map (Definition 4) is
a weakly local $(k_0, k_1)$-isomorphic surjection. -/
theorem IsPseudoCovering.surjective_and_isWeaklyLocalDigitalIso
    {E B : DigitalTopology.DigitalImage} {p : E.carrier → B.carrier}
    (hp : IsPseudoCovering E B p) :
    Function.Surjective p ∧ IsWeaklyLocalDigitalIso E B p :=
  ⟨hp.1, hp.isDigitalCovering.isLocalDigitalIso.isWeaklyLocalDigitalIso⟩

/-- **Corollary 3.5(1) & (2) (converse refutation)**: A weakly local $(k_0, k_1)$-isomorphic
surjection need not be a pseudo-$(k_0, k_1)$-covering map of Definition 4 (witnessed by `(1.1)`). -/
theorem not_forall_surjective_wlIso_imp_isPseudoCovering :
    ¬ ∀ (E B : DigitalTopology.DigitalImage),
      E.graph.Connected → B.graph.Connected →
      ∀ (p : E.carrier → B.carrier),
        (Function.Surjective p ∧ IsWeaklyLocalDigitalIso E B p) → IsPseudoCovering E B p := by
  intro hall
  let c₄ := DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
  have hc₄ := DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)
  let B₄ := scCurveImage (by decide) le_rfl (by decide) c₄
  let p₄ := posCycleWrapMap (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) c₄
  have hB₄ : B₄.graph.Connected := scCurveImage_connected (by decide) le_rfl (by decide) hc₄
  have hp₄ : IsPseudoCovering posIntLine B₄ p₄ :=
    hall posIntLine B₄ posIntLine_connected hB₄ p₄
      ⟨posCycleWrapMap_surjective (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) c₄,
       isWeaklyLocalDigitalIso_posCycleWrapMap
         (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄⟩
  exact not_isPseudoCovering_posCycleWrapMap
    (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄ hp₄

/-- **Corollary 3.5(1) refutation**: Equivalence between $WL$-$(k_0, k_1)$-isomorphic surjections
and pseudo-$(k_0, k_1)$-covering maps of Definition 4 fails in general. -/
theorem not_forall_surjective_wlIso_iff_isPseudoCovering :
    ¬ ∀ (E B : DigitalTopology.DigitalImage),
      E.graph.Connected → B.graph.Connected →
      ∀ (p : E.carrier → B.carrier),
        ((Function.Surjective p ∧ IsWeaklyLocalDigitalIso E B p) ↔ IsPseudoCovering E B p) := by
  intro hall
  exact not_forall_surjective_wlIso_imp_isPseudoCovering
    fun E B hE hB p hwl ↦ (hall E B hE hB p).mp hwl

/-- **Corollary 3.5(3)**: Every weakly local $(k_0, k_1)$-isomorphic surjection is a revised
pseudo-$(k_0, k_1)$-covering map. -/
theorem isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso
    {E B : DigitalTopology.DigitalImage} {p : E.carrier → B.carrier}
    (hsurj : Function.Surjective p) (hwl : IsWeaklyLocalDigitalIso E B p) :
    IsRevisedPseudoCovering E B p := by
  rw [isRevisedPseudoCovering_iff_fibre]
  refine ⟨hsurj, fun b ↦ ⟨biUnion_fibre_digitalNbhd_subset_preimage hwl b,
    fun e₁ he₁ e₂ he₂ hne ↦ hwl.disjoint_digitalNbhd hne (he₁.trans he₂.symm),
    fun e he ↦ ?_⟩⟩
  have hcont := (isDigitalContinuous_iff_image_digitalNbhd E B p).mp hwl.isDigitalContinuous e
  have hm : Set.MapsTo p (digitalNbhd E e) (digitalNbhd B b) := by
    intro x hx
    have hpe : p e = b := he
    rw [← hpe]
    exact hcont (Set.mem_image_of_mem p hx)
  refine ⟨hm, (isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff_isDigitalIso hm).mpr ?_⟩
  rw [isWeaklyLocalDigitalIso_def] at hwl
  exact hwl e

/-- **Section 4 Characterization**: A map `p : E.carrier → B.carrier` between digital images is a
revised pseudo-$(k_0, k_1)$-covering map if and only if it is a weakly local
$(k_0, k_1)$-isomorphic surjection. -/
theorem isRevisedPseudoCovering_iff_surjective_and_isWeaklyLocalDigitalIso
    (E B : DigitalTopology.DigitalImage) (p : E.carrier → B.carrier) :
    IsRevisedPseudoCovering E B p ↔ Function.Surjective p ∧ IsWeaklyLocalDigitalIso E B p := by
  refine ⟨fun hp ↦ ?_, fun ⟨hsurj, hwl⟩ ↦
    isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso hsurj hwl⟩
  rw [isRevisedPseudoCovering_iff_fibre] at hp
  refine ⟨hp.1, isWeaklyLocalDigitalIso_iff.mpr fun x ↦ ?_⟩
  obtain ⟨_, _, hwl⟩ := hp.2 (p x)
  obtain ⟨hm, hi⟩ := hwl x rfl
  exact (isGraphWeaklyLocalDigitalIso_restrict_nbhd_iff hm).mp hi

/-- **Section 1 Confirmation**: The wrapping map $p : (\mathbb{Z}^+, 2) \to SC_k^{n, l}$
($l \ge 4$) in `(1.1)` is a revised pseudo-$(2, k)$-covering map. -/
theorem isRevisedPseudoCovering_posCycleWrapMap {n t l : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hl : 4 ≤ l) {c : Fin l → (Fin n → ℤ)}
    (hc : (SimpleGraph.digitalGridGraph n t).IsSimpleClosedCurve l c) :
    IsRevisedPseudoCovering posIntLine (scCurveImage hn ht1 htn c)
      (posCycleWrapMap hn ht1 htn hl c) :=
  isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso
    (posCycleWrapMap_surjective hn ht1 htn hl c)
    (isWeaklyLocalDigitalIso_posCycleWrapMap hn ht1 htn hl hc)

/-- **Section 4 Forward Implication**: Every digital $(k_0, k_1)$-covering map is a revised
pseudo-$(k_0, k_1)$-covering map. -/
theorem IsDigitalCovering.isRevisedPseudoCovering {E B : DigitalTopology.DigitalImage}
    {p : E.carrier → B.carrier} (hp : IsDigitalCovering E B p) :
    IsRevisedPseudoCovering E B p :=
  isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso
    hp.1 hp.isLocalDigitalIso.isWeaklyLocalDigitalIso

/-- **Section 4 Non-Reversibility**: A revised pseudo-$(k_0, k_1)$-covering map need not be a
digital $(k_0, k_1)$-covering map, even between connected digital images (witnessed by `(1.1)`). -/
theorem exists_isRevisedPseudoCovering_not_isDigitalCovering :
    ∃ (E B : DigitalTopology.DigitalImage) (p : E.carrier → B.carrier),
      E.graph.Connected ∧ B.graph.Connected ∧
      IsRevisedPseudoCovering E B p ∧ ¬ IsDigitalCovering E B p := by
  let c₄ := DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
  have hc₄ := DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)
  let B₄ := scCurveImage (by decide) le_rfl (by decide) c₄
  let p₄ := posCycleWrapMap (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) c₄
  refine ⟨posIntLine, B₄, p₄, posIntLine_connected,
    scCurveImage_connected (by decide) le_rfl (by decide) hc₄,
    isRevisedPseudoCovering_posCycleWrapMap (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄,
    fun hdc ↦ not_isPseudoCovering_posCycleWrapMap
      (by decide) le_rfl (by decide) (by decide : 4 ≤ 4) hc₄ hdc.isPseudoCovering⟩

/-! ### 5. Positive Covering Witness and Finite Connected Separation Witness -/

/-- Positive non-degenerate covering witness: the integer-line wrapping map
$(\mathbb{Z}, 2) \to SC_4^{2, 4}$ is a digital $(2, 4)$-covering map (and hence both a
pseudo-$(2, 4)$-covering map and a revised pseudo-$(2, 4)$-covering map), while failing to be a
global $(2, 4)$-isomorphism. -/
theorem isDigitalCovering_intLine_scFourCycle :
    let c₄ := DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
    let hc₄ := DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)
    let B₄ := scCurveImage (by decide) le_rfl (by decide) c₄
    let w₄ : DigitalTopology.DigitalImage.intLine.carrier → B₄.carrier :=
      DigitalTopology.DigitalImage.ofSimpleClosedCurveWrap (by decide) le_rfl (by decide) hc₄
    IsDigitalCovering DigitalTopology.DigitalImage.intLine B₄ w₄ ∧
      IsPseudoCovering DigitalTopology.DigitalImage.intLine B₄ w₄ ∧
      IsRevisedPseudoCovering DigitalTopology.DigitalImage.intLine B₄ w₄ ∧
      ¬ IsDigitalIso DigitalTopology.DigitalImage.intLine B₄ w₄ := by
  intro c₄ hc₄ B₄ w₄
  have hloc : IsLocalDigitalIso DigitalTopology.DigitalImage.intLine B₄ w₄ :=
    DigitalTopology.isLocalDigitalIso_ofSimpleClosedCurveWrap (by decide) le_rfl (by decide) hc₄
  have hsurj : Function.Surjective w₄ := by
    rw [show (w₄ : DigitalTopology.DigitalImage.intLine.carrier → B₄.carrier) =
        SimpleGraph.cycleWrapMap c₄ ∘ ⇑DigitalTopology.DigitalImage.intLineGraphEquiv from
      DigitalTopology.DigitalImage.ofSimpleClosedCurveWrap_def
        (by decide) le_rfl (by decide) hc₄]
    exact (SimpleGraph.cycleWrapMap_surjective c₄).comp
      DigitalTopology.DigitalImage.intLineGraphEquiv.surjective
  have hdc : IsDigitalCovering DigitalTopology.DigitalImage.intLine B₄ w₄ :=
    hloc.isDigitalCovering_of_surjective hsurj
  refine ⟨hdc, hdc.isPseudoCovering, hdc.isRevisedPseudoCovering, fun hiso ↦ ?_⟩
  have h0 : w₄ (DigitalTopology.DigitalImage.intLineGraphEquiv.symm 0) =
      w₄ (DigitalTopology.DigitalImage.intLineGraphEquiv.symm 4) := by
    apply Subtype.ext
    simp only [w₄, DigitalTopology.DigitalImage.ofSimpleClosedCurveWrap_apply,
      DigitalTopology.DigitalImage.intLineGraphEquiv.apply_symm_apply,
      SimpleGraph.cycleWrapMap_apply]
    congr 1
  have heq := (isDigitalIso_iff.mp hiso).1.injective h0
  have h04 := congrArg DigitalTopology.DigitalImage.intLineGraphEquiv heq
  simp only [DigitalTopology.DigitalImage.intLineGraphEquiv.apply_symm_apply] at h04
  omega

/-- Finite $5$-point digital interval image $(\{0, 1, 2, 3, 4\}, 2)$ in $\mathbb{Z}$. -/
def finiteFiveLine : DigitalTopology.DigitalImage where
  dim := 1
  dim_pos := Nat.one_pos
  adjParam := 1
  adjParam_pos := le_rfl
  adjParam_le := le_rfl
  carrier := {p : Fin 1 → ℤ | 0 ≤ p 0 ∧ p 0 ≤ 4}

/-- Canonical point `i : Fin 5` in `finiteFiveLine.carrier`. -/
def finiteFivePoint (i : Fin 5) : finiteFiveLine.carrier :=
  ⟨fun _ ↦ (i.val : ℤ),
    ⟨Int.natCast_nonneg i.val, Int.ofNat_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩⟩

private lemma finiteFiveLine_eq_point (x : finiteFiveLine.carrier) :
    ∃ i : Fin 5, x = finiteFivePoint i := by
  have hx0 : 0 ≤ x.1 ⟨0, Nat.one_pos⟩ := x.2.1
  have hx4 : x.1 ⟨0, Nat.one_pos⟩ ≤ 4 := x.2.2
  refine ⟨⟨(x.1 ⟨0, Nat.one_pos⟩).natAbs, by omega⟩, Subtype.ext (funext fun j ↦ ?_)⟩
  rw [Fin.eq_zero j]
  simp only [finiteFivePoint]
  rw [show (0 : Fin 1) = ⟨0, Nat.one_pos⟩ from rfl]
  exact (Int.natAbs_of_nonneg hx0).symm

@[simp]
private lemma finiteFivePoint_inj {i j : Fin 5} :
    finiteFivePoint i = finiteFivePoint j ↔ i = j := by
  constructor
  · intro h
    have h0 := congrFun (congrArg Subtype.val h) ⟨0, Nat.one_pos⟩
    simp only [finiteFivePoint] at h0
    exact Fin.ext (Int.ofNat.inj h0)
  · rintro rfl
    rfl

private lemma finiteFiveLine_adj_iff (i j : Fin 5) :
    finiteFiveLine.graph.Adj (finiteFivePoint i) (finiteFivePoint j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [DigitalTopology.DigitalImage.graph_adj_iff]
  dsimp only [finiteFiveLine]
  rw [SimpleGraph.digitalGridGraph_one, SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one,
    abs_eq (by decide : (0 : ℤ) ≤ 1)]
  simp only [finiteFivePoint]
  omega

private lemma finiteFiveLine_reach_zero (i : Fin 5) :
    finiteFiveLine.graph.Reachable (finiteFivePoint 0) (finiteFivePoint i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hm : m < 5 := by omega
    exact (ih hm).trans ((finiteFiveLine_adj_iff ⟨m, hm⟩ ⟨m + 1, hk⟩).mpr (Or.inl rfl)).reachable

/-- The finite $5$-point digital interval `finiteFiveLine` is connected. -/
theorem finiteFiveLine_connected : finiteFiveLine.graph.Connected := by
  have : Nonempty finiteFiveLine.carrier := ⟨finiteFivePoint 0⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨i, rfl⟩ := finiteFiveLine_eq_point x
  obtain ⟨j, rfl⟩ := finiteFiveLine_eq_point y
  exact (finiteFiveLine_reach_zero i).symm.trans (finiteFiveLine_reach_zero j)

/-- Wrapping map $q : (\{0, 1, 2, 3, 4\}, 2) \to SC_4^{2, 4}$ given by $q(t) = c_{t \bmod 4}$. -/
def finiteFiveCycleWrapMap : finiteFiveLine.carrier → scFourCycleImage.carrier :=
  fun x ↦
    ⟨DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
      ⟨(x.1 ⟨0, Nat.one_pos⟩).natAbs % 4, Nat.mod_lt _ (by decide)⟩, ⟨_, rfl⟩⟩

private lemma finiteFiveCycleWrapMap_point (i : Fin 5) :
    finiteFiveCycleWrapMap (finiteFivePoint i) =
      ⟨DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
        ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨_, rfl⟩⟩ := by
  apply Subtype.ext
  rfl

/-- Finite connected separation witness for Section 4: `finiteFiveCycleWrapMap` from the
$5$-point digital interval `finiteFiveLine` onto `scFourCycleImage` ($SC_4^{2, 4}$) is a
revised pseudo-$(2, 4)$-covering map that is not a digital $(2, 4)$-covering map. -/
theorem exists_finite_isRevisedPseudoCovering_not_isDigitalCovering :
    IsRevisedPseudoCovering finiteFiveLine scFourCycleImage finiteFiveCycleWrapMap ∧
      ¬ IsDigitalCovering finiteFiveLine scFourCycleImage finiteFiveCycleWrapMap := by
  have hc₄ := DigitalTopology.isSimpleClosedCurve_scFourCycle 2 1 (by decide) le_rfl (by decide)
  have hsurj : Function.Surjective finiteFiveCycleWrapMap := by
    rintro ⟨_, k, rfl⟩
    refine ⟨finiteFivePoint ⟨k.val, by omega⟩, Subtype.ext ?_⟩
    simp only [finiteFiveCycleWrapMap_point, Nat.mod_eq_of_lt k.isLt, Fin.eta]
    rfl
  have hwl : IsWeaklyLocalDigitalIso finiteFiveLine scFourCycleImage finiteFiveCycleWrapMap := by
    rw [isWeaklyLocalDigitalIso_iff]
    intro x
    obtain ⟨m, rfl⟩ := finiteFiveLine_eq_point x
    refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := finiteFiveLine_eq_point u
      obtain ⟨j, rfl⟩ := finiteFiveLine_eq_point v
      rw [mem_digitalNbhd_iff, finiteFivePoint_inj, finiteFiveLine_adj_iff] at hu hv
      have hidx : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
          ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ :=
        hc₄.2.1 (congrArg Subtype.val huv)
      have hval := congrArg Fin.val hidx
      simp only at hval
      have hi : i.val < 5 := i.isLt
      have hj : j.val < 5 := j.isLt
      have hm : m.val < 5 := m.isLt
      exact congrArg finiteFivePoint (Fin.ext (by omega))
    · obtain ⟨i, rfl⟩ := finiteFiveLine_eq_point u
      obtain ⟨j, rfl⟩ := finiteFiveLine_eq_point v
      rw [mem_digitalNbhd_iff, finiteFivePoint_inj, finiteFiveLine_adj_iff] at hu hv
      change (SimpleGraph.digitalGridGraph 2 1).Adj
          (DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
            ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
          (DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide)
            ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩) ↔
        finiteFiveLine.graph.Adj (finiteFivePoint i) (finiteFivePoint j)
      rw [hc₄.2.2, cycleGraph_adj_iff_int_mod (by decide : 4 ≤ 4), finiteFiveLine_adj_iff]
      revert hu hv
      fin_cases m <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨isRevisedPseudoCovering_of_surjective_and_isWeaklyLocalDigitalIso hsurj hwl, fun hdc ↦ ?_⟩
  have hloc := hdc.isLocalDigitalIso
  let b₃ : scFourCycleImage.carrier :=
    ⟨DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide) ⟨3, by decide⟩, ⟨_, rfl⟩⟩
  have hb₃ : b₃ ∈ digitalNbhd scFourCycleImage
      (finiteFiveCycleWrapMap (finiteFivePoint 0)) := by
    rw [mem_digitalNbhd_iff]
    right
    change (SimpleGraph.digitalGridGraph 2 1).Adj
      (DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide) ⟨0, by decide⟩)
      (DigitalTopology.scFourCycle 2 1 (by decide) le_rfl (by decide) ⟨3, by decide⟩)
    rw [hc₄.2.2, cycleGraph_adj_iff_int_mod (by decide : 4 ≤ 4)]
    decide
  obtain ⟨u, hu, huEq⟩ := (isLocalDigitalIso_iff.mp hloc (finiteFivePoint 0)).1.surjOn hb₃
  obtain ⟨i, rfl⟩ := finiteFiveLine_eq_point u
  rw [mem_digitalNbhd_iff, finiteFivePoint_inj, finiteFiveLine_adj_iff] at hu
  have hidx : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨3, by decide⟩ :=
    hc₄.2.1 (congrArg Subtype.val huEq)
  have hval := congrArg Fin.val hidx
  simp only at hval
  omega

end Papers.arxiv_2306_01235
