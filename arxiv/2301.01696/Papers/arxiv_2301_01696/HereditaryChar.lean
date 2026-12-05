module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import Papers.arxiv_2301_01696.FineGrainedClique
public import Papers.arxiv_2301_01696.BicliqueHost
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic

/-!
# Characterization of Non-Matching-Splittable Hereditary Graph Classes (Theorem 3.5 / Jansen–Marx)

This module defines the four canonical hereditary obstruction families from Section 3 of
Goldberg–Roth (`arXiv:2301.01696`):
- `cliqueClass` ($\mathcal{F}_\omega$): all complete graphs $K_k$,
- `bicliqueClass` ($\mathcal{F}_\beta$): all complete bipartite graphs $K_{a,b}$,
- `p2PackingClass` ($\mathcal{F}_{P_2}$): all $P_2$-packings $k P_2$,
- `trianglePackingClass` ($\mathcal{F}_{K_3}$): all triangle packings $k K_3$,

and proves `matchsplit_characterisation` (`thm:matchsplit_characterisation`, Jansen–Marx Thm 3.5):
every hereditary graph class `ℋ` that is not matching splittable contains at least one of
`cliqueClass`, `bicliqueClass`, `p2PackingClass`, or `trianglePackingClass`.
-/

public section

open Cslib.Complexity

namespace Papers.arxiv_2301_01696

/-! ### 1. Canonical Graph Constructors and Isomorphism-Closed Classes -/

/-- The complete bipartite graph `K_{a, b}` on `{0, ..., a + b - 1}` with parts `{0, ..., a - 1}`
and `{a, ..., a + b - 1}`. -/
@[expose]
def completeBipartiteMN (a b : ℕ) : Graph :=
  ⟨List.range (a + b), (List.range a).flatMap fun i => (List.range b).map fun j => (i, a + j)⟩

/-- The `P_2`-packing `k P_2` (disjoint union of `k` paths of length `2`) on `{0, ..., 3k - 1}`. -/
@[expose]
def p2Packing (k : ℕ) : Graph :=
  ⟨List.range (3 * k),
    (List.range k).flatMap fun i => [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)]⟩

theorem p2Packing_def (k : ℕ) :
    p2Packing k = (
      ⟨List.range (3 * k),
        (List.range k).flatMap fun i => [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)]⟩) := rfl

theorem p2Packing_eq_fun :
    p2Packing = fun k =>
      ⟨List.range (3 * k),
        (List.range k).flatMap fun i => [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)]⟩ := rfl

/-- The triangle packing `k K_3` (disjoint union of `k` triangles) on `{0, ..., 3k - 1}`. -/
@[expose]
def trianglePacking (k : ℕ) : Graph :=
  ⟨List.range (3 * k),
    (List.range k).flatMap fun i =>
      [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)]⟩

theorem trianglePacking_def (k : ℕ) :
    trianglePacking k = (
      ⟨List.range (3 * k),
        (List.range k).flatMap fun i =>
          [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)]⟩) := rfl

theorem trianglePacking_eq_fun :
    trianglePacking = fun k =>
      ⟨List.range (3 * k),
        (List.range k).flatMap fun i =>
          [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)]⟩ := rfl

/-- `ℱ_ω`: the isomorphism-closed class of all complete graphs. -/
@[expose]
def cliqueClass : Set Graph :=
  {H | ∃ k : ℕ, Nonempty (H.induced ≃g (completeGraph k).induced)}

/-- `ℱ_β`: the isomorphism-closed class of all complete bipartite graphs. -/
@[expose]
def bicliqueClass : Set Graph :=
  {H | ∃ a b : ℕ, Nonempty (H.induced ≃g (completeBipartiteMN a b).induced)}

/-- `ℱ_{P_2}`: the isomorphism-closed class of all `P_2`-packings. -/
@[expose]
def p2PackingClass : Set Graph :=
  {H | ∃ k : ℕ, Nonempty (H.induced ≃g (p2Packing k).induced)}

/-- `ℱ_{K_3}`: the isomorphism-closed class of all triangle packings. -/
@[expose]
def trianglePackingClass : Set Graph :=
  {H | ∃ k : ℕ, Nonempty (H.induced ≃g (trianglePacking k).induced)}

theorem completeGraph_mem_cliqueClass (k : ℕ) : completeGraph k ∈ cliqueClass :=
  ⟨k, ⟨SimpleGraph.Iso.refl⟩⟩

theorem completeBipartiteMN_adj_iff (a b u v : ℕ) :
    (completeBipartiteMN a b).toSimpleGraph.Adj u v ↔
      (u < a ∧ a ≤ v ∧ v < a + b) ∨ (v < a ∧ a ≤ u ∧ u < a + b) := by
  simp only [Graph.toSimpleGraph, completeBipartiteMN, List.mem_flatMap,
    List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩⟩
    · exact Or.inl ⟨hi, by omega, by omega⟩
    · exact Or.inr ⟨hi, by omega, by omega⟩
  · rintro (⟨hu, hav, hv⟩ | ⟨hv, hau, hu⟩)
    · exact ⟨by omega, Or.inl ⟨u, hu, v - a, by omega, rfl, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨v, hv, u - a, by omega, rfl, by omega⟩⟩

theorem completeBipartite_eq_MN (k : ℕ) :
    Nonempty ((completeBipartite k).induced ≃g (completeBipartiteMN k k).induced) := by
  refine ⟨⟨Equiv.subtypeEquivRight (fun x => by
    simp only [completeBipartite_def, completeBipartiteMN, List.mem_range]; omega), ?_⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  simp only [Equiv.subtypeEquivRight_apply_coe, Graph.induced_adj,
    completeBipartite_adj_iff, completeBipartiteMN_adj_iff]
  omega

theorem completeBipartite_mem_bicliqueClass (k : ℕ) : completeBipartite k ∈ bicliqueClass :=
  ⟨k, k, completeBipartite_eq_MN k⟩

theorem p2Packing_adj_iff (k u v : ℕ) :
    (p2Packing k).toSimpleGraph.Adj u v ↔
      ∃ i < k, (u = 3 * i ∧ v = 3 * i + 1) ∨ (u = 3 * i + 1 ∧ v = 3 * i) ∨
        (u = 3 * i + 1 ∧ v = 3 * i + 2) ∨ (u = 3 * i + 2 ∧ v = 3 * i + 1) := by
  simp only [Graph.toSimpleGraph, p2Packing, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨i, hi, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by omega, Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by omega, Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by omega, Or.inl ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by omega, Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem trianglePacking_adj_iff (k u v : ℕ) :
    (trianglePacking k).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ u < 3 * k ∧ v < 3 * k ∧ u / 3 = v / 3 := by
  simp only [Graph.toSimpleGraph, trianglePacking, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨hne, by omega, by omega, by omega⟩
  · rintro ⟨hne, hu, hv, hdiv⟩
    refine ⟨hne, ?_⟩
    have hi : u / 3 < k := by omega
    have hu' : u = 3 * (u / 3) ∨ u = 3 * (u / 3) + 1 ∨ u = 3 * (u / 3) + 2 := by omega
    have hv' : v = 3 * (u / 3) ∨ v = 3 * (u / 3) + 1 ∨ v = 3 * (u / 3) + 2 := by omega
    rcases hu' with hu0 | hu1 | hu2 <;> rcases hv' with hv0 | hv1 | hv2
    · exact absurd (by omega) hne
    · exact Or.inl ⟨u / 3, hi, Or.inl ⟨hu0, hv1⟩⟩
    · exact Or.inl ⟨u / 3, hi, Or.inr (Or.inr ⟨hu0, hv2⟩)⟩
    · exact Or.inr ⟨u / 3, hi, Or.inl ⟨hv0, hu1⟩⟩
    · exact absurd (by omega) hne
    · exact Or.inl ⟨u / 3, hi, Or.inr (Or.inl ⟨hu1, hv2⟩)⟩
    · exact Or.inr ⟨u / 3, hi, Or.inr (Or.inr ⟨hv0, hu2⟩)⟩
    · exact Or.inr ⟨u / 3, hi, Or.inr (Or.inl ⟨hv1, hu2⟩)⟩
    · exact absurd (by omega) hne

theorem p2Packing_mem_p2PackingClass (k : ℕ) : p2Packing k ∈ p2PackingClass :=
  ⟨k, ⟨SimpleGraph.Iso.refl⟩⟩

theorem trianglePacking_mem_trianglePackingClass (k : ℕ) :
    trianglePacking k ∈ trianglePackingClass :=
  ⟨k, ⟨SimpleGraph.Iso.refl⟩⟩

theorem p2Packing_distinctVertices_length (k : ℕ) :
    (p2Packing k).distinctVertices.length = 3 * k := by
  rw [Graph.length_distinctVertices, p2Packing, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range]

theorem trianglePacking_distinctVertices_length (k : ℕ) :
    (trianglePacking k).distinctVertices.length = 3 * k := by
  rw [Graph.length_distinctVertices, trianglePacking, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range]

theorem completeBipartite_distinctVertices_length (k : ℕ) :
    (completeBipartite k).distinctVertices.length = 2 * k := by
  rw [Graph.length_distinctVertices, completeBipartite_def,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range]

/-! ### 2. Hereditary Closure Helpers -/

theorem IsHereditary.mem_of_induced_iso {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    {H G : Graph} (hH : H ∈ ℋ) {S : Set {v // v ∈ H.vertices}}
    (e : G.induced ≃g H.induced.induce S) : G ∈ ℋ := by
  obtain ⟨H', hH', ⟨e'⟩⟩ := hHer.2 hH S
  exact (hHer.1 ⟨e.trans e'.symm⟩).mpr hH'

private theorem completeGraph_induced_sub {k m : ℕ} (hkm : k ≤ m) :
    ∃ S : Set {v // v ∈ (completeGraph m).vertices},
      Nonempty ((completeGraph k).induced ≃g (completeGraph m).induced.induce S) := by
  let eK := completeGraph_induced_iso k
  let eM := completeGraph_induced_iso m
  let S : Set {v // v ∈ (completeGraph m).vertices} := {x | (eM x).1 < k}
  refine ⟨S, ⟨⟨⟨fun x => ⟨eM.symm (Fin.castLE hkm (eK x)), by
      change (eM (eM.symm (Fin.castLE hkm (eK x)))).1 < k
      simp⟩,
    fun y => eK.symm ⟨(eM y.1).1, y.2⟩,
    fun x => by simp,
    fun y => Subtype.ext (by simp)⟩, ?_⟩⟩⟩
  intro u v
  simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
  have hM := eM.symm.map_rel_iff (a := Fin.castLE hkm (eK u)) (b := Fin.castLE hkm (eK v))
  have hK := eK.map_rel_iff (a := u) (b := v)
  rw [hM, ← hK]
  change Fin.castLE hkm (eK u) ≠ Fin.castLE hkm (eK v) ↔ eK u ≠ eK v
  exact ⟨fun h hEq => h (congrArg _ hEq), fun h hEq => h (Fin.castLE_injective hkm hEq)⟩

private theorem completeBipartiteMN_induced_sub {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    ∃ S : Set {v // v ∈ (completeBipartite m).vertices},
      Nonempty ((completeBipartiteMN a b).induced ≃g (completeBipartite m).induced.induce S) := by
  let S : Set {v // v ∈ (completeBipartite m).vertices} :=
    {x | x.1 < a ∨ (m ≤ x.1 ∧ x.1 < m + b)}
  refine ⟨S, ⟨⟨⟨fun x => ⟨⟨if x.1 < a then x.1 else m + (x.1 - a),
      List.mem_range.mpr (by have := List.mem_range.mp x.2; split_ifs <;> omega)⟩,
      by
        have hx : x.1 < a + b := List.mem_range.mp x.2
        change (if x.1 < a then x.1 else m + (x.1 - a)) < a ∨
          (m ≤ (if x.1 < a then x.1 else m + (x.1 - a)) ∧
            (if x.1 < a then x.1 else m + (x.1 - a)) < m + b)
        split_ifs <;> omega⟩,
    fun y => ⟨if y.1.1 < a then y.1.1 else a + (y.1.1 - m),
      List.mem_range.mpr (by rcases y.2 with h1 | ⟨h1, h2⟩ <;> split_ifs <;> omega)⟩,
    fun x => by
      ext; dsimp only; have := List.mem_range.mp x.2
      split_ifs <;> omega,
    fun y => by
      ext; dsimp only; rcases y.2 with h1 | ⟨h1, h2⟩ <;> split_ifs <;> omega⟩, ?_⟩⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u < a + b := List.mem_range.mp hu
  have hv' : v < a + b := List.mem_range.mp hv
  simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
    Graph.induced_adj, completeBipartite_adj_iff, completeBipartiteMN_adj_iff]
  split_ifs <;> omega

private theorem p2Packing_induced_sub {k m : ℕ} (hkm : k ≤ m) :
    ∃ S : Set {v // v ∈ (p2Packing m).vertices},
      Nonempty ((p2Packing k).induced ≃g (p2Packing m).induced.induce S) := by
  refine ⟨{x | x.1 < 3 * k}, ⟨⟨⟨fun x => ⟨⟨x.1, List.mem_range.mpr (by
      have := List.mem_range.mp x.2; omega)⟩, List.mem_range.mp x.2⟩,
    fun y => ⟨y.1.1, List.mem_range.mpr y.2⟩,
    fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext rfl)⟩, ?_⟩⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u < 3 * k := List.mem_range.mp hu
  have hv' : v < 3 * k := List.mem_range.mp hv
  simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
    Graph.induced_adj, p2Packing_adj_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, ?_, h⟩
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩

private theorem trianglePacking_induced_sub {k m : ℕ} (hkm : k ≤ m) :
    ∃ S : Set {v // v ∈ (trianglePacking m).vertices},
      Nonempty ((trianglePacking k).induced ≃g (trianglePacking m).induced.induce S) := by
  refine ⟨{x | x.1 < 3 * k}, ⟨⟨⟨fun x => ⟨⟨x.1, List.mem_range.mpr (by
      have := List.mem_range.mp x.2; omega)⟩, List.mem_range.mp x.2⟩,
    fun y => ⟨y.1.1, List.mem_range.mpr y.2⟩,
    fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext rfl)⟩, ?_⟩⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : u < 3 * k := List.mem_range.mp hu
  have hv' : v < 3 * k := List.mem_range.mp hv
  simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
    Graph.induced_adj, trianglePacking_adj_iff]
  omega

theorem cliqueClass_subset_of_forall {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (h : ∀ k : ℕ, completeGraph k ∈ ℋ) : cliqueClass ⊆ ℋ := by
  rintro H ⟨k, ⟨e⟩⟩
  exact (hHer.1 ⟨e⟩).mpr (h k)

theorem bicliqueClass_subset_of_forall {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (h : ∀ k : ℕ, completeBipartite k ∈ ℋ) : bicliqueClass ⊆ ℋ := by
  rintro H ⟨a, b, ⟨e⟩⟩
  obtain ⟨S, ⟨eS⟩⟩ := completeBipartiteMN_induced_sub (le_max_left a b) (le_max_right a b)
  exact hHer.mem_of_induced_iso (h (max a b)) (e.trans eS)

theorem p2PackingClass_subset_of_forall {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (h : ∀ k : ℕ, p2Packing k ∈ ℋ) : p2PackingClass ⊆ ℋ := by
  rintro H ⟨k, ⟨e⟩⟩
  exact (hHer.1 ⟨e⟩).mpr (h k)

theorem trianglePackingClass_subset_of_forall {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (h : ∀ k : ℕ, trianglePacking k ∈ ℋ) : trianglePackingClass ⊆ ℋ := by
  rintro H ⟨k, ⟨e⟩⟩
  exact (hHer.1 ⟨e⟩).mpr (h k)

/-! ### 3. Multicolor Ramsey Bound (via `SimpleGraph.ramseyNumber_le_card_iff`) -/

private noncomputable def multicolorRamsey : ℕ → ℕ → ℕ
  | 0, _ => 2
  | 1, m => m
  | c + 1, m => SimpleGraph.ramseyNumber m (multicolorRamsey c m)

private theorem exists_monochromatic_of_multicolorRamsey (c m : ℕ) :
    ∀ {n : ℕ}, multicolorRamsey c m ≤ n → ∀ col : Fin n → Fin n → Fin c,
      ∃ (k : Fin c) (s : Finset (Fin n)),
        s.card = m ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → col a b = k := by
  induction c with
  | zero =>
    intro n hn col
    exact Fin.elim0 (col ⟨0, by unfold multicolorRamsey at hn; omega⟩
      ⟨1, by unfold multicolorRamsey at hn; omega⟩)
  | succ c ih =>
    cases c with
    | zero =>
      intro n hn col
      change m ≤ n at hn
      refine ⟨0, Finset.univ.image (Fin.castLE hn), ?_, fun a _ b _ _ => Fin.ext (by omega)⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hn), Finset.card_fin]
    | succ c' =>
      intro n hn col
      let R' := multicolorRamsey (c' + 1) m
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => u ≠ v ∧ col (min u v) (max u v) = Fin.last (c' + 1)
          symm := ⟨fun u v ⟨hne, hc⟩ => ⟨hne.symm, by rwa [min_comm, max_comm]⟩⟩
          loopless := ⟨fun u h => h.1 rfl⟩ }
      have hram : SimpleGraph.ramseyNumber m R' ≤ Fintype.card (Fin n) := by
        simpa [R', multicolorRamsey] using hn
      rcases (SimpleGraph.ramseyNumber_le_card_iff.mp hram) G with ⟨s, hs⟩ | ⟨s, hs⟩
      · refine ⟨Fin.last (c' + 1), s, hs.2, fun a ha b hb hab => ?_⟩
        have hadj := hs.1 ha hb hab.ne
        have hmin : min a b = a := min_eq_left hab.le
        have hmax : max a b = b := max_eq_right hab.le
        simpa [G, hmin, hmax] using hadj.2
      · let emb : Fin R' ↪o Fin n := s.orderEmbOfFin hs.2
        have hne_last : ∀ i j : Fin R', i < j → col (emb i) (emb j) ≠ Fin.last (c' + 1) := by
          intro i j hij hEq
          have hlt : emb i < emb j := emb.strictMono hij
          have hadj : G.Adj (emb i) (emb j) :=
            ⟨hlt.ne, by rwa [min_eq_left hlt.le, max_eq_right hlt.le]⟩
          exact hs.1 (s.orderEmbOfFin_mem hs.2 i) (s.orderEmbOfFin_mem hs.2 j) hlt.ne hadj
        let col' : Fin R' → Fin R' → Fin (c' + 1) := fun i j =>
          if h : (col (emb i) (emb j)).1 < c' + 1 then ⟨(col (emb i) (emb j)).1, h⟩
          else ⟨0, Nat.succ_pos c'⟩
        obtain ⟨k, s', hs'_card, hs'_mono⟩ := ih le_rfl col'
        refine ⟨k.castSucc, s'.image emb, ?_, fun a ha b hb hab => ?_⟩
        · rw [Finset.card_image_of_injective _ emb.injective, hs'_card]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          have hij : i < j := (emb.lt_iff_lt).mp hab
          have hnl := hne_last i j hij
          have hlt_c : (col (emb i) (emb j)).1 < c' + 1 := by
            have h1 := (col (emb i) (emb j)).2
            have h2 : (col (emb i) (emb j)).1 ≠ c' + 1 := fun h =>
              hnl (Fin.ext h)
            omega
          have hmono := hs'_mono i hi j hj hij
          dsimp only [col'] at hmono
          simp only [hlt_c, ↓reduceDIte] at hmono
          exact Fin.ext (by simpa using congrArg Fin.val hmono)

/-! ### 4. Proof of `thm:matchsplit_characterisation` (Jansen–Marx Theorem 3.5) -/

/-- A `3`-element triple `(a, b, c)` in `G` with `b` adjacent to both `a` and `c` (inducing either
`P_2` when `¬G.Adj a c`, or `K_3` when `G.Adj a c`). -/
private def IsVeeOrTri {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  let := Classical.propDecidable
  ∃ a b c : V, T = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c

/-- Maximal pairwise-disjoint collection of `3`-vertex connected induced subgraphs leaves a
matching. -/
private theorem exists_maximal_veeOrTri_packing {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ 𝒞 : Finset (Finset V),
      (∀ T ∈ 𝒞, IsVeeOrTri G T) ∧
      (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → Disjoint T₁ T₂) ∧
      HasMatchingSplitLe G (3 * 𝒞.card) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Valid : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun 𝒞 =>
      (∀ T ∈ 𝒞, IsVeeOrTri G T) ∧ (∀ T₁ ∈ 𝒞, ∀ T₂ ∈ 𝒞, T₁ ≠ T₂ → Disjoint T₁ T₂)
  have hne : Valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩⟩
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := Valid.exists_max_image Finset.card hne
  obtain ⟨h𝒞_vt, h𝒞_disj⟩ := (Finset.mem_filter.mp h𝒞_mem).2
  refine ⟨𝒞, h𝒞_vt, h𝒞_disj, ?_⟩
  let S : Finset V := 𝒞.biUnion id
  have hS_card : S.card ≤ 3 * 𝒞.card := by
    have h1 := Finset.card_biUnion_le (s := 𝒞) (t := id)
    have h2 : ∑ T ∈ 𝒞, T.card ≤ ∑ _T ∈ 𝒞, 3 := Finset.sum_le_sum fun T hT => by
      obtain ⟨a, b, c, rfl, hab, hbc, hac, _, _⟩ := h𝒞_vt T hT
      simp [hab, hbc, hac]
    simpa [Finset.sum_const, mul_comm] using h1.trans h2
  refine ⟨S, hS_card, ?_⟩
  intro v u₁ u₂ hadj₁ hadj₂
  by_contra hne_u
  have hne_u_val : u₁.1 ≠ u₂.1 := fun h => hne_u (Subtype.ext h)
  let T₀ : Finset V := {u₁.1, v.1, u₂.1}
  have hT₀_vt : IsVeeOrTri G T₀ :=
    ⟨u₁.1, v.1, u₂.1, rfl, Subtype.val_injective.ne hadj₁.ne.symm,
      Subtype.val_injective.ne hadj₂.ne, hne_u_val, hadj₁.symm, hadj₂⟩
  have hT₀_disj : ∀ T ∈ 𝒞, Disjoint T₀ T := fun T hT => by
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact u₁.2 hxS
    · exact v.2 hxS
    · exact u₂.2 hxS
  have hT₀_notMem : T₀ ∉ 𝒞 := fun hmem =>
    Finset.disjoint_left.mp (hT₀_disj T₀ hmem)
      (Finset.mem_insert_self u₁.1 _) (Finset.mem_insert_self u₁.1 _)
  have hins_mem : insert T₀ 𝒞 ∈ Valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact hT₀_vt
      · exact h𝒞_vt T hT'
    · intro T₁ hT₁ T₂ hT₂ hne12
      rcases Finset.mem_insert.mp hT₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hT₂ with rfl | h2
      · exact absurd rfl hne12
      · exact hT₀_disj T₂ h2
      · exact (hT₀_disj T₁ h1).symm
      · exact h𝒞_disj T₁ h1 T₂ h2 hne12
  have hle := h𝒞_max (insert T₀ 𝒞) hins_mem
  rw [Finset.card_insert_of_notMem hT₀_notMem] at hle
  omega

/-- **Theorem 3.5 of Jansen–Marx (`thm:matchsplit_characterisation`)**:
Every hereditary graph class `ℋ` that is not matching splittable contains at least one of
`cliqueClass` ($\mathcal{F}_\omega$), `bicliqueClass` ($\mathcal{F}_\beta$),
`p2PackingClass` ($\mathcal{F}_{P_2}$), or `trianglePackingClass` ($\mathcal{F}_{K_3}$). -/
theorem matchsplit_characterisation {ℋ : Set Graph} (hHer : IsHereditary ℋ)
    (hNot : ¬IsMatchingSplittable ℋ) :
    cliqueClass ⊆ ℋ ∨ bicliqueClass ⊆ ℋ ∨ p2PackingClass ⊆ ℋ ∨ trianglePackingClass ⊆ ℋ := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hNoClique, hNoBiclique, hNoP2, hNoTri⟩
  -- Extract finite forbidden sizes `t₁, t₂, t₃, t₄` and take `t := max 1 (max ...)`
  have ht₁ : ∃ t₁, completeGraph t₁ ∉ ℋ := by
    by_contra hall; push Not at hall; exact hNoClique (cliqueClass_subset_of_forall hHer hall)
  have ht₂ : ∃ t₂, completeBipartite t₂ ∉ ℋ := by
    by_contra hall; push Not at hall; exact hNoBiclique (bicliqueClass_subset_of_forall hHer hall)
  have ht₃ : ∃ t₃, p2Packing t₃ ∉ ℋ := by
    by_contra hall; push Not at hall; exact hNoP2 (p2PackingClass_subset_of_forall hHer hall)
  have ht₄ : ∃ t₄, trianglePacking t₄ ∉ ℋ := by
    by_contra hall; push Not at hall; exact hNoTri (trianglePackingClass_subset_of_forall hHer hall)
  obtain ⟨t₁, ht₁⟩ := ht₁
  obtain ⟨t₂, ht₂⟩ := ht₂
  obtain ⟨t₃, ht₃⟩ := ht₃
  obtain ⟨t₄, ht₄⟩ := ht₄
  let t : ℕ := max 1 (max t₁ (max t₂ (max t₃ t₄)))
  have ht_pos : 1 ≤ t := le_max_left 1 _
  have hKt_not : completeGraph t ∉ ℋ := fun h => by
    obtain ⟨S, ⟨eS⟩⟩ := completeGraph_induced_sub (by omega : t₁ ≤ t)
    exact ht₁ (hHer.mem_of_induced_iso h eS)
  have hKtt_not : completeBipartite t ∉ ℋ := fun h => by
    obtain ⟨S, ⟨eS⟩⟩ := completeBipartiteMN_induced_sub (a := t₂) (b := t₂) (m := t)
      (by omega) (by omega)
    obtain ⟨eMN⟩ := completeBipartite_eq_MN t₂
    exact ht₂ (hHer.mem_of_induced_iso h (eMN.trans eS))
  have hP2_not : p2Packing t ∉ ℋ := fun h => by
    obtain ⟨S, ⟨eS⟩⟩ := p2Packing_induced_sub (by omega : t₃ ≤ t)
    exact ht₃ (hHer.mem_of_induced_iso h eS)
  have hTri_not : trianglePacking t ∉ ℋ := fun h => by
    obtain ⟨S, ⟨eS⟩⟩ := trianglePacking_induced_sub (by omega : t₄ ≤ t)
    exact ht₄ (hHer.mem_of_induced_iso h eS)
  -- Ramsey threshold `R_pack` bounding the number of same-type disjoint 3-sets
  let R_t : ℕ := SimpleGraph.ramseyNumber t t
  let s_mono : ℕ := max t (2 * R_t)
  let q_cliq : ℕ := multicolorRamsey 9 s_mono
  let R_pack : ℕ := SimpleGraph.ramseyNumber q_cliq t
  -- Show `ℋ` is matching splittable with bound `3 * (2 * R_pack)` — contradiction!
  refine hNot ⟨3 * (2 * R_pack), fun H hH => ?_⟩
  obtain ⟨𝒞, h𝒞_vt, h𝒞_disj, hMS⟩ := exists_maximal_veeOrTri_packing H.induced
  suffices hcard_le : 𝒞.card ≤ 2 * R_pack by
    obtain ⟨S, hS_card, hS_split⟩ := hMS
    exact ⟨S, hS_card.trans (by omega), hS_split⟩
  -- Helper: `H` has no `t`-clique
  have hNoKt_H : ∀ C : Finset {v // v ∈ H.vertices}, ¬H.induced.IsNClique t C := by
    intro C hC
    let eC : Fin t ≃ C := (Fintype.equivFinOfCardEq (by simp [hC.2])).symm
    let eK := (completeGraph_induced_iso t).toEquiv
    have hiso : (completeGraph t).induced ≃g H.induced.induce (C : Set {v // v ∈ H.vertices}) :=
      { toEquiv := eK.trans eC
        map_rel_iff' := fun {u v} => by
          have h1 : (completeGraph t).induced.Adj u v ↔ eK u ≠ eK v :=
            ((completeGraph_induced_iso t).map_rel_iff' (a := u) (b := v)).symm
          rw [h1]
          simp only [Equiv.trans_apply, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
          constructor
          · intro hadj hEq
            exact hadj.ne (congrArg Subtype.val (congrArg eC hEq))
          · intro hne
            exact hC.1 (eC (eK u)).2 (eC (eK v)).2
              (fun h => hne (eC.injective (Subtype.ext h))) }
    exact hKt_not (hHer.mem_of_induced_iso hH hiso)
  -- Helper: `H` has no induced `K_{t, t}` given disjoint `t`-independent sets with all cross-edges
  have hNoKtt_H : ∀ A B : Finset {v // v ∈ H.vertices},
      Disjoint A B → H.induced.IsNIndepSet t A → H.induced.IsNIndepSet t B →
      (∀ x ∈ A, ∀ y ∈ B, H.induced.Adj x y) → False := by
    intro A B hdisj hA hB hcross
    let eA : Fin t ≃ A := (Fintype.equivFinOfCardEq (by simp [hA.2])).symm
    let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hB.2])).symm
    let AB : Set {v // v ∈ H.vertices} := (A ∪ B : Finset _)
    have hAB_card : Fintype.card AB = 2 * t := by
      simp [AB, Finset.card_union_of_disjoint hdisj, hA.2, hB.2, two_mul]
    let toAB : {u // u ∈ (completeBipartite t).vertices} → AB := fun u =>
      if hu : u.1 < t then ⟨(eA ⟨u.1, hu⟩).1, Finset.mem_union_left B (eA ⟨u.1, hu⟩).2⟩
      else ⟨(eB ⟨u.1 - t, by have := List.mem_range.mp u.2; omega⟩).1,
        Finset.mem_union_right A (eB ⟨u.1 - t, by have := List.mem_range.mp u.2; omega⟩).2⟩
    have htoAB_inj : Function.Injective toAB := fun u v hEq => by
      have hval := congrArg Subtype.val hEq
      dsimp only [toAB] at hval
      split_ifs at hval with hu hv hv
      · have := eA.injective (Subtype.ext hval)
        exact Subtype.ext (by simpa using congrArg Fin.val this)
      · exact absurd (eB ⟨v.1 - t, _⟩).2
          (Finset.disjoint_left.mp hdisj (hval ▸ (eA ⟨u.1, hu⟩).2))
      · exact absurd (eA ⟨v.1, hv⟩).2
          (Finset.disjoint_right.mp hdisj (hval ▸ (eB ⟨u.1 - t, _⟩).2))
      · have := eB.injective (Subtype.ext hval)
        have h1 := congrArg Fin.val this
        dsimp only at h1
        have hu' := List.mem_range.mp u.2; have hv' := List.mem_range.mp v.2
        exact Subtype.ext (by omega)
    have hcard_eq : Fintype.card {u // u ∈ (completeBipartite t).vertices} = Fintype.card AB := by
      rw [hAB_card]
      have h1 : Fintype.card {u // u ∈ (completeBipartite t).vertices} =
          (completeBipartite t).distinctVertices.length := by
        rw [Fintype.card_congr (completeBipartite t).vertexEquiv.symm, Fintype.card_fin]
      rw [h1, completeBipartite_distinctVertices_length]
    let equivAB : {u // u ∈ (completeBipartite t).vertices} ≃ AB :=
      Equiv.ofBijective toAB ((Fintype.bijective_iff_injective_and_card toAB).mpr
        ⟨htoAB_inj, hcard_eq⟩)
    have hiso : (completeBipartite t).induced ≃g H.induced.induce AB :=
      { toEquiv := equivAB
        map_rel_iff' := fun {u v} => by
          have hu' : u.1 < 2 * t := List.mem_range.mp u.2
          have hv' : v.1 < 2 * t := List.mem_range.mp v.2
          simp only [equivAB, Equiv.ofBijective_apply, SimpleGraph.comap_adj,
            Function.Embedding.coe_subtype, Graph.induced_adj, completeBipartite_adj_iff]
          dsimp only [toAB]
          split_ifs with hu hv hv
          · constructor
            · intro hadj
              exact absurd hadj (hA.1 (eA ⟨u.1, hu⟩).2 (eA ⟨v.1, hv⟩).2
                (fun h => hadj.ne (congrArg Subtype.val h)))
            · intro h; omega
          · exact ⟨fun _ => Or.inl ⟨hu, by omega, hv'⟩,
              fun _ => hcross _ (eA ⟨u.1, hu⟩).2 _ (eB _).2⟩
          · exact ⟨fun _ => Or.inr ⟨hv, by omega, hu'⟩,
              fun _ => (hcross _ (eA ⟨v.1, hv⟩).2 _ (eB _).2).symm⟩
          · constructor
            · intro hadj
              exact absurd hadj (hB.1 (eB _).2 (eB _).2
                (fun h => hadj.ne (congrArg Subtype.val h)))
            · intro h; omega }
    exact hKtt_not (hHer.mem_of_induced_iso hH hiso)
  -- Main contradiction: suppose `2 * R_pack < 𝒞.card`
  by_contra hgt
  push Not at hgt
  let 𝒞_tri := 𝒞.filter fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.induced.Adj x y
  let 𝒞_p2 := 𝒞.filter fun T => ¬(∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.induced.Adj x y)
  have hsum : 𝒞_tri.card + 𝒞_p2.card = 𝒞.card :=
    Finset.card_filter_add_card_filter_not _
  -- Common reduction for a homogeneous family `𝒟 ⊆ 𝒞` of size `≥ R_pack`
  have hhom : ∀ (isTri : Bool) (𝒟 : Finset (Finset {v // v ∈ H.vertices})),
      𝒟 ⊆ 𝒞 → R_pack ≤ 𝒟.card →
      (∀ T ∈ 𝒟, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.induced.Adj x y) ↔ isTri = true) → False := by
    intro isTri 𝒟 h𝒟_sub h𝒟_card h𝒟_type
    let e𝒟 : Fin 𝒟.card ≃ 𝒟 := (Fintype.equivFinOfCardEq (by simp)).symm
    -- Extract ordered 3-vertex tuple `f i : Fin 3 → V` for each `i : Fin 𝒟.card`
    have htriple : ∀ i : Fin 𝒟.card,
        ∃ f : Fin 3 → {v // v ∈ H.vertices},
          (e𝒟 i).1 = {f 0, f 1, f 2} ∧
          Function.Injective f ∧
          H.induced.Adj (f 0) (f 1) ∧ H.induced.Adj (f 1) (f 2) ∧
          (H.induced.Adj (f 0) (f 2) ↔ isTri = true) := fun i => by
      obtain ⟨a, b, c, hT, hab, hbc, hac, hadj1, hadj2⟩ := h𝒞_vt (e𝒟 i).1 (h𝒟_sub (e𝒟 i).2)
      let f : Fin 3 → {v // v ∈ H.vertices} := ![a, b, c]
      refine ⟨f, by convert hT <;> rfl, ?_, hadj1, hadj2, ?_⟩
      · intro x y hEq; fin_cases x <;> fin_cases y <;> simp_all [f]
      · rw [← h𝒟_type (e𝒟 i).1 (e𝒟 i).2]
        constructor
        · intro hac_adj x hx y hy hxy
          rw [hT] at hx hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hadj1
          · exact hac_adj
          · exact hadj1.symm
          · exact absurd rfl hxy
          · exact hadj2
          · exact hac_adj.symm
          · exact hadj2.symm
          · exact absurd rfl hxy
        · intro hall
          exact hall a (by rw [hT]; simp) c (by rw [hT]; simp) hac
    choose f hf_set hf_inj hf_01 hf_12 hf_02 using htriple
    have hf_mem : ∀ i k, f i k ∈ (e𝒟 i).1 := fun i k => by
      rw [hf_set i]; fin_cases k <;> simp
    have hf_disj : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b := fun i j hij a b hEq => by
      have hneT : (e𝒟 i).1 ≠ (e𝒟 j).1 := fun h => hij (e𝒟.injective (Subtype.ext h))
      have hd := h𝒞_disj _ (h𝒟_sub (e𝒟 i).2) _ (h𝒟_sub (e𝒟 j).2) hneT
      exact Finset.disjoint_left.mp hd (hf_mem i a) (hEq ▸ hf_mem j b)
    -- Auxiliary interaction graph `Γ` on `Fin 𝒟.card`
    let Γ : SimpleGraph (Fin 𝒟.card) :=
      { Adj := fun i j => i ≠ j ∧ ∃ a b : Fin 3, H.induced.Adj (f i a) (f j b)
        symm := ⟨fun i j ⟨hne, a, b, h⟩ => ⟨hne.symm, b, a, h.symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hramΓ : SimpleGraph.ramseyNumber q_cliq t ≤ Fintype.card (Fin 𝒟.card) := by
      simpa [R_pack] using h𝒟_card
    rcases (SimpleGraph.ramseyNumber_le_card_iff.mp hramΓ) Γ with ⟨J, hJ⟩ | ⟨I, hI⟩
    · -- `Γ` has a `q_cliq`-clique `J`: apply 9-color Ramsey to edge-pair types `(a, b)`
      let eJ : Fin q_cliq ↪o Fin 𝒟.card := J.orderEmbOfFin hJ.2
      have hpair_ex : ∀ x y : Fin q_cliq, x < y →
          ∃ p : Fin 9, H.induced.Adj (f (eJ x) ⟨p.1 / 3, by omega⟩)
            (f (eJ y) ⟨p.1 % 3, by omega⟩) := fun x y hxy => by
        have hadj := hJ.1 (J.orderEmbOfFin_mem hJ.2 x) (J.orderEmbOfFin_mem hJ.2 y)
          (eJ.strictMono hxy).ne
        obtain ⟨a, b, hab⟩ := hadj.2
        refine ⟨⟨3 * a.1 + b.1, by omega⟩, ?_⟩
        convert hab using 2 <;> ext <;> dsimp only <;> omega
      let col : Fin q_cliq → Fin q_cliq → Fin 9 := fun x y =>
        if h : x < y then (hpair_ex x y h).choose else 0
      obtain ⟨p₀, M, hM_card, hM_mono⟩ :=
        exists_monochromatic_of_multicolorRamsey 9 s_mono le_rfl col
      let a₀ : Fin 3 := ⟨p₀.1 / 3, by omega⟩
      let b₀ : Fin 3 := ⟨p₀.1 % 3, by omega⟩
      have hM_adj : ∀ x ∈ M, ∀ y ∈ M, x < y → H.induced.Adj (f (eJ x) a₀) (f (eJ y) b₀) := by
        intro x hx y hy hxy
        have hspec := (hpair_ex x y hxy).choose_spec
        have hc := hM_mono x hx y hy hxy
        dsimp only [col] at hc
        simp only [hxy, ↓reduceDIte] at hc
        dsimp only [a₀, b₀]
        rw [← hc]
        exact hspec
      by_cases hab_eq : a₀ = b₀
      · -- Case A: `a₀ = b₀` yields a `t`-clique in `H`!
        let eM : Fin s_mono ↪o Fin q_cliq := M.orderEmbOfFin hM_card
        let C : Finset {v // v ∈ H.vertices} :=
          (Finset.univ : Finset (Fin t)).image fun k =>
            f (eJ (eM ⟨k.1, lt_of_lt_of_le k.2 (le_max_left t _)⟩)) a₀
        refine hNoKt_H C ⟨?_, ?_⟩
        · intro u hu v hv huv
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hv
          have hk_ne : k₁ ≠ k₂ := fun h => huv (by rw [h])
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hlt' : eM ⟨k₁.1, lt_of_lt_of_le k₁.2 (le_max_left t _)⟩ <
                eM ⟨k₂.1, lt_of_lt_of_le k₂.2 (le_max_left t _)⟩ :=
              eM.strictMono (Fin.mk_lt_mk.mpr hlt)
            simpa [hab_eq] using hM_adj _ (M.orderEmbOfFin_mem hM_card _) _
              (M.orderEmbOfFin_mem hM_card _) hlt'
          · have hlt' : eM ⟨k₂.1, lt_of_lt_of_le k₂.2 (le_max_left t _)⟩ <
                eM ⟨k₁.1, lt_of_lt_of_le k₁.2 (le_max_left t _)⟩ :=
              eM.strictMono (Fin.mk_lt_mk.mpr hgt)
            have h1 := hM_adj _ (M.orderEmbOfFin_mem hM_card _) _
              (M.orderEmbOfFin_mem hM_card _) hlt'
            rw [← hab_eq] at h1
            exact h1.symm
        · rw [Finset.card_image_of_injective, Finset.card_fin]
          intro k₁ k₂ hEq
          by_contra hne
          exact hf_disj _ _ (fun h => hne (Fin.ext (by
            have h1 := congrArg Fin.val (eM.injective (eJ.injective h))
            simpa using h1))) a₀ a₀ hEq
      · -- Case B: `a₀ ≠ b₀` splits `M` into two `R_t`-sets with complete bipartite cross-edges!
        let eM : Fin s_mono ↪o Fin q_cliq := M.orderEmbOfFin hM_card
        have h2Rt : 2 * R_t ≤ s_mono := le_max_right t _
        let A₀ : Finset {v // v ∈ H.vertices} :=
          (Finset.univ : Finset (Fin R_t)).image fun k => f (eJ (eM ⟨k.1, by omega⟩)) a₀
        let B₀ : Finset {v // v ∈ H.vertices} :=
          (Finset.univ : Finset (Fin R_t)).image fun k => f (eJ (eM ⟨R_t + k.1, by omega⟩)) b₀
        have hA₀_card : A₀.card = R_t := by
          rw [Finset.card_image_of_injective, Finset.card_fin]
          intro k₁ k₂ hEq
          by_contra hne
          exact hf_disj _ _ (fun h => hne (Fin.ext (by
            have h1 := congrArg Fin.val (eM.injective (eJ.injective h))
            simpa using h1))) a₀ a₀ hEq
        have hB₀_card : B₀.card = R_t := by
          rw [Finset.card_image_of_injective, Finset.card_fin]
          intro k₁ k₂ hEq
          by_contra hne
          exact hf_disj _ _ (fun h => hne (Fin.ext (by
            have := eM.injective (eJ.injective h)
            have h1 := congrArg Fin.val this; dsimp only at h1; omega))) b₀ b₀ hEq
        have hAB_disj : Disjoint A₀ B₀ := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hxA
          obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp hxB
          exact hf_disj _ _ (fun h => by
            have := eM.injective (eJ.injective h)
            have h1 := congrArg Fin.val this; dsimp only at h1; omega) b₀ a₀ hEq
        have hAB_cross : ∀ x ∈ A₀, ∀ y ∈ B₀, H.induced.Adj x y := by
          intro x hx y hy
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy
          have hlt : eM ⟨k₁.1, by omega⟩ < eM ⟨R_t + k₂.1, by omega⟩ :=
            eM.strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact hM_adj _ (M.orderEmbOfFin_mem hM_card _) _ (M.orderEmbOfFin_mem hM_card _) hlt
        -- Extract `t`-independent sets `A' ⊆ A₀` and `B' ⊆ B₀` via 2-color Ramsey
        have hex_indep : ∀ X : Finset {v // v ∈ H.vertices}, X.card = R_t →
            ∃ Y : Finset {v // v ∈ H.vertices}, Y ⊆ X ∧ H.induced.IsNIndepSet t Y := by
          intro X hX
          have hramX : SimpleGraph.ramseyNumber t t ≤ Fintype.card X := by
            simp [R_t, hX]
          rcases (SimpleGraph.ramseyNumber_le_card_iff.mp hramX)
              (H.induced.induce (X : Set {v // v ∈ H.vertices})) with ⟨S, hS⟩ | ⟨S, hS⟩
          · exfalso
            refine hNoKt_H (S.image Subtype.val) ⟨?_, ?_⟩
            · intro u hu v hv huv
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
              exact hS.1 hx hy (fun h => huv (congrArg Subtype.val h))
            · rw [Finset.card_image_of_injective _ Subtype.val_injective, hS.2]
          · refine ⟨S.image Subtype.val, fun x hx => ?_, ?_, ?_⟩
            · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
            · intro u hu v hv huv
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
              exact hS.1 hx hy (fun h => huv (congrArg Subtype.val h))
            · rw [Finset.card_image_of_injective _ Subtype.val_injective, hS.2]
        obtain ⟨A', hA'_sub, hA'_ind⟩ := hex_indep A₀ hA₀_card
        obtain ⟨B', hB'_sub, hB'_ind⟩ := hex_indep B₀ hB₀_card
        exact hNoKtt_H A' B' (Disjoint.mono hA'_sub hB'_sub hAB_disj) hA'_ind hB'_ind
          (fun x hx y hy => hAB_cross x (hA'_sub hx) y (hB'_sub hy))
    · -- `Γ` has a `t`-independent set `I`: yields induced `t P_2` or `t K_3`!
      let eI : Fin t ↪o Fin 𝒟.card := I.orderEmbOfFin hI.2
      let U : Finset {v // v ∈ H.vertices} :=
        (Finset.univ : Finset (Fin t × Fin 3)).image fun p => f (eI p.1) p.2
      have htoU_inj : Function.Injective (fun p : Fin t × Fin 3 => f (eI p.1) p.2) := by
        rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hEq
        by_cases hi : i₁ = i₂
        · subst hi; exact Prod.ext rfl (hf_inj (eI i₁) hEq)
        · exact absurd hEq (hf_disj _ _ (fun h => hi (eI.injective h)) a₁ a₂)
      have hU_card : U.card = 3 * t := by
        rw [Finset.card_image_of_injective _ htoU_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, mul_comm]
      have hno_cross : ∀ i₁ i₂ : Fin t, i₁ ≠ i₂ → ∀ a b : Fin 3,
          ¬H.induced.Adj (f (eI i₁) a) (f (eI i₂) b) := fun i₁ i₂ hne a b hadj =>
        hI.1 (I.orderEmbOfFin_mem hI.2 i₁) (I.orderEmbOfFin_mem hI.2 i₂)
          (fun h => hne (eI.injective h)) ⟨fun h => hne (eI.injective h), a, b, hadj⟩
      let target : Graph := if isTri then trianglePacking t else p2Packing t
      have htarget_verts : target.vertices = List.range (3 * t) := by cases isTri <;> rfl
      let toU : {u // u ∈ target.vertices} → (U : Set {v // v ∈ H.vertices}) := fun u =>
        have hu : u.1 < 3 * t := List.mem_range.mp (htarget_verts ▸ u.2)
        ⟨f (eI ⟨u.1 / 3, by omega⟩) ⟨u.1 % 3, by omega⟩,
          Finset.mem_image.mpr ⟨(⟨u.1 / 3, by omega⟩, ⟨u.1 % 3, by omega⟩),
            Finset.mem_univ _, rfl⟩⟩
      have htoU_inj' : Function.Injective toU := fun u v hEq => by
        have hu : u.1 < 3 * t := List.mem_range.mp (htarget_verts ▸ u.2)
        have hv : v.1 < 3 * t := List.mem_range.mp (htarget_verts ▸ v.2)
        have hval : (toU u).1 = (toU v).1 := congrArg Subtype.val hEq
        dsimp only [toU] at hval
        have h1 := htoU_inj (a₁ := (⟨u.1 / 3, by omega⟩, ⟨u.1 % 3, by omega⟩))
          (a₂ := (⟨v.1 / 3, by omega⟩, ⟨v.1 % 3, by omega⟩)) hval
        have hdiv : u.1 / 3 = v.1 / 3 := congrArg (fun p => p.1.1) h1
        have hmod : u.1 % 3 = v.1 % 3 := congrArg (fun p => p.2.1) h1
        exact Subtype.ext (by omega)
      have hcard_eq : Fintype.card {u // u ∈ target.vertices} =
          Fintype.card (U : Set {v // v ∈ H.vertices}) := by
        have h1 : Fintype.card {u // u ∈ target.vertices} = target.distinctVertices.length := by
          rw [Fintype.card_congr target.vertexEquiv.symm, Fintype.card_fin]
        rw [h1]
        have h2 : Fintype.card (U : Set {v // v ∈ H.vertices}) = U.card := by simp
        rw [h2, hU_card]
        cases isTri
        · exact p2Packing_distinctVertices_length t
        · exact trianglePacking_distinctVertices_length t
      let equivU : {u // u ∈ target.vertices} ≃ (U : Set {v // v ∈ H.vertices}) :=
        Equiv.ofBijective toU ((Fintype.bijective_iff_injective_and_card toU).mpr
          ⟨htoU_inj', hcard_eq⟩)
      have htarget_adj : ∀ u v : ℕ, u < 3 * t → v < 3 * t →
          (target.toSimpleGraph.Adj u v ↔
            if isTri then u ≠ v ∧ u / 3 = v / 3
            else u / 3 = v / 3 ∧ ((u % 3 = 0 ∧ v % 3 = 1) ∨ (u % 3 = 1 ∧ v % 3 = 0) ∨
              (u % 3 = 1 ∧ v % 3 = 2) ∨ (u % 3 = 2 ∧ v % 3 = 1))) := by
        intro u v hu hv
        cases isTri
        · dsimp only [target]
          simp only [Bool.false_eq_true, ↓reduceIte, p2Packing_adj_iff]
          constructor
          · rintro ⟨j, hj, h⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              omega
          · rintro ⟨hdiv, h⟩; refine ⟨u / 3, by omega, ?_⟩
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        · dsimp only [target]
          simp only [↓reduceIte, trianglePacking_adj_iff]
          omega
      have hiso : target.induced ≃g H.induced.induce (U : Set {v // v ∈ H.vertices}) :=
        { toEquiv := equivU
          map_rel_iff' := fun {u v} => by
            have hu : u.1 < 3 * t := List.mem_range.mp (htarget_verts ▸ u.2)
            have hv : v.1 < 3 * t := List.mem_range.mp (htarget_verts ▸ v.2)
            simp only [equivU, Equiv.ofBijective_apply, SimpleGraph.comap_adj,
              Function.Embedding.coe_subtype, Graph.induced_adj]
            dsimp only [toU]
            rw [htarget_adj u.1 v.1 hu hv]
            by_cases hdiv : u.1 / 3 = v.1 / 3
            · have hi_eq : (⟨u.1 / 3, by omega⟩ : Fin t) = ⟨v.1 / 3, by omega⟩ := Fin.ext hdiv
              rw [hi_eq]
              set i := eI ⟨v.1 / 3, by omega⟩
              have h01 := hf_01 i; have h12 := hf_12 i
              have hu3 : u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 := by omega
              have hv3 : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
              by_cases hTri : isTri = true
              · simp only [hTri, ↓reduceIte]
                have h02 : H.induced.Adj (f i 0) (f i 2) := (hf_02 i).mpr hTri
                rcases hu3 with hu3 | hu3 | hu3 <;> rcases hv3 with hv3 | hv3 | hv3 <;>
                  simp only [hu3, hv3]
                · exact ⟨fun h => absurd rfl h.ne, fun h => by omega⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h01⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h02⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h01.symm⟩
                · exact ⟨fun h => absurd rfl h.ne, fun h => by omega⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h12⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h02.symm⟩
                · exact ⟨fun _ => ⟨by omega, hdiv⟩, fun _ => h12.symm⟩
                · exact ⟨fun h => absurd rfl h.ne, fun h => by omega⟩
              · simp only [hTri, Bool.false_eq_true, ↓reduceIte]
                have h02 : ¬H.induced.Adj (f i 0) (f i 2) := fun h => hTri ((hf_02 i).mp h)
                rcases hu3 with hu3 | hu3 | hu3 <;> rcases hv3 with hv3 | hv3 | hv3 <;>
                  simp only [hu3, hv3]
                · exact ⟨fun h => absurd rfl h.ne, fun h => by simp at h⟩
                · exact ⟨fun _ => by simp [hdiv], fun _ => h01⟩
                · exact ⟨fun h => absurd h h02, fun h => by simp at h⟩
                · exact ⟨fun _ => by simp [hdiv], fun _ => h01.symm⟩
                · exact ⟨fun h => absurd rfl h.ne, fun h => by simp at h⟩
                · exact ⟨fun _ => by simp [hdiv], fun _ => h12⟩
                · exact ⟨fun h => absurd h.symm h02, fun h => by simp at h⟩
                · exact ⟨fun _ => by simp [hdiv], fun _ => h12.symm⟩
                · exact ⟨fun h => absurd rfl h.ne, fun h => by simp at h⟩
            · have hi_ne : (⟨u.1 / 3, by omega⟩ : Fin t) ≠ ⟨v.1 / 3, by omega⟩ := fun h =>
                hdiv (congrArg Fin.val h)
              constructor
              · intro hadj; exact absurd hadj (hno_cross _ _ hi_ne _ _)
              · intro hadj
                split_ifs at hadj
                · exact absurd hadj.2 hdiv
                · exact absurd hadj.1 hdiv }
      by_cases hTri : isTri = true
      · have ht_eq : target = trianglePacking t := by simp [target, hTri]
        rw [ht_eq] at hiso
        exact hTri_not (hHer.mem_of_induced_iso hH hiso)
      · have ht_eq : target = p2Packing t := by simp [target, hTri]
        rw [ht_eq] at hiso
        exact hP2_not (hHer.mem_of_induced_iso hH hiso)
  by_cases h1 : R_pack ≤ 𝒞_tri.card
  · exact hhom true 𝒞_tri (Finset.filter_subset _ _) h1 fun T hT =>
      ⟨fun _ => rfl, fun _ => (Finset.mem_filter.mp hT).2⟩
  · exact hhom false 𝒞_p2 (Finset.filter_subset _ _) (by omega) fun T hT =>
      ⟨fun h => absurd h (Finset.mem_filter.mp hT).2, fun h => by cases h⟩

end Papers.arxiv_2301_01696
