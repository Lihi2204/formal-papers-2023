module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.GraphAPI
public import Papers.arxiv_2306_11883.TadpoleStructure

import Papers.arxiv_2306_11883.TadpoleStep1
import Papers.arxiv_2306_11883.TadpoleStep2
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Non-Edge-Costliness of Tadpole Graphs (`arXiv:2306.11883v3`)

Formalizes Section 2 of Klyachko–Terekhov, *Invariant systems of weighted representatives*
(`arXiv:2306.11883v3`, `DOR-PR-E.TEX`, lines 328–537), resolving
Question 2 of `[KL21]` in the negative for every tadpole graph:

1. **Main structural bound** (`IsTadpoleGraph.exists_symEdgeTransversal_le`, `tadpole_repESym_le`):
   If `K` is a finite connected tadpole graph (`IsTadpoleGraph K`, having a unique vertex `v₀` of
   degree `1` whose deletion leaves a vertex-transitive core `K₀`), then for every (possibly
   infinite) graph `Γ`, `repESym K Γ ≤ (|E(K)| - 1) * repE K Γ`. The proof combines Step 1
   (`tadpole_step1`) and Step 2 (`tadpole_step2`).
2. **Non-edge-costliness and pan-graph corollaries** (`IsTadpoleGraph.not_isEdgeCostly`,
   `ncard_edgeSet_cycleGraph`, `ncard_edgeSet_panGraph`, `repESym_le_panGraph`,
   `not_isEdgeCostly_panGraph`, `not_isEdgeCostly_panGraph_three`):
   Every tadpole graph `K` satisfies `¬ IsEdgeCostly.{u} K` in every universe `u` (in particular
   `panGraph n` for `3 ≤ n`, including the tailed triangle `panGraph 3` of Fig. 1 and Fig. 2).
3. **Self-representativeness, overlapping triangles, and edge-costliness witnesses**
   (`isSymEdgeTransversal_panGraph_three_tail`, `repE_panGraph_three_self`,
   `repESym_panGraph_three_self`, `diamondTailGraph`, `diamondTailGraph_def`,
   `witness_tadpole_overlapping_triangles`, `isEdgeCostly_top_fin_two`):
   Self-representativeness `repE (panGraph 3) (panGraph 3) = 1 = repESym (panGraph 3) (panGraph 3)`,
   an explicit six-vertex witness with overlapping `C₃` cores `{0, 1, 2}` and `{0, 2, 3}`
   realizing `repE (panGraph 3) diamondTailGraph = 1` and
   `repESym (panGraph 3) diamondTailGraph = 1`, and a positive non-vacuity witness showing
   `IsEdgeCostly.{u} (⊤ : SimpleGraph (Fin 2))` via `m.toNat` disjoint copies of `K₂`.

## Main declarations

- `Papers.«arxiv-2306.11883».IsTadpoleGraph.exists_symEdgeTransversal_le`
- `Papers.«arxiv-2306.11883».tadpole_repESym_le`
- `Papers.«arxiv-2306.11883».IsTadpoleGraph.not_isEdgeCostly`
- `Papers.«arxiv-2306.11883».ncard_edgeSet_cycleGraph`,
  `Papers.«arxiv-2306.11883».ncard_edgeSet_panGraph`,
  `Papers.«arxiv-2306.11883».repESym_le_panGraph`,
  `Papers.«arxiv-2306.11883».not_isEdgeCostly_panGraph`,
  `Papers.«arxiv-2306.11883».not_isEdgeCostly_panGraph_three`
- `Papers.«arxiv-2306.11883».isSymEdgeTransversal_panGraph_three_tail`,
  `Papers.«arxiv-2306.11883».repE_panGraph_three_self`,
  `Papers.«arxiv-2306.11883».repESym_panGraph_three_self`
- `Papers.«arxiv-2306.11883».diamondTailGraph`, `Papers.«arxiv-2306.11883».diamondTailGraph_def`,
  `Papers.«arxiv-2306.11883».witness_tadpole_overlapping_triangles`
- `Papers.«arxiv-2306.11883».isEdgeCostly_top_fin_two`

## Source correspondence

- `DOR-PR-E.TEX`:
  - Theorem on edge representativeness of tadpole graphs (lines 328–341):
    `IsTadpoleGraph.exists_symEdgeTransversal_le`, `tadpole_repESym_le`,
    `IsTadpoleGraph.not_isEdgeCostly`.
  - Tailed triangle and pan-graph examples (Fig. 1 and Fig. 2):
    `not_isEdgeCostly_panGraph`, `not_isEdgeCostly_panGraph_three`.
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph

/-! ### 1. Main Theorem on Non-Edge-Costliness of Tadpole Graphs -/

section MainTheorem

/-- **Tadpole transversal symmetrization theorem** (`DOR-PR-E.TEX` lines 328–341):
if `K` is a finite connected tadpole graph (`IsTadpoleGraph K`) and `Γ` admits a finite edge
transversal `X` of copies of `K`, then `Γ` admits an `(Aut Γ)`-invariant finite edge transversal
`Y` of copies of `K` with `Y.ncard ≤ X.ncard * (K.edgeSet.ncard - 1)`. -/
theorem IsTadpoleGraph.exists_symEdgeTransversal_le {V W : Type*} {K : SimpleGraph W}
    (hK : IsTadpoleGraph K) {Γ : SimpleGraph V} {X : Set (Sym2 V)}
    (hX_fin : X.Finite) (hX_trans : IsEdgeTransversal K Γ X) :
    ∃ Y : Set (Sym2 V), Y.Finite ∧ IsSymEdgeTransversal K Γ Y ∧
      Y.ncard ≤ X.ncard * (K.edgeSet.ncard - 1) := by
  obtain ⟨v₀, hv₀, _⟩ := hK.existsUnique_ncard_neighborSet_eq_one
  obtain ⟨Y', hY'_fin, hY'_aut, hY'_le, hdisj⟩ := tadpole_step1 hK hv₀ Γ hX_fin hX_trans
  let X' := X \ Y'
  have hX'_fin : X'.Finite := hX_fin.sdiff
  have hX'_trans : IsEdgeTransversal K (Γ.deleteEdges Y') X' := hX_trans.sdiff_deleteEdges
  obtain ⟨Y'', hY''_fin, hY''_aut, hY''_trans, hY''_le⟩ :=
    tadpole_step2 hK hv₀ hY'_aut hX'_fin hX'_trans hdisj
  refine ⟨Y' ∪ Y'', hY'_fin.union hY''_fin,
    isSymEdgeTransversal_iff.mpr
      ⟨hY''_trans.union_of_deleteEdges (isAutInvariantEdges_iff.mp hY'_aut).1,
        hY'_aut.union hY''_aut⟩, ?_⟩
  have hsplit : (X ∩ Y').ncard + X'.ncard = X.ncard := by
    have hdiff : X \ (X ∩ Y') = X' := by ext e; simp [X']
    have hsum := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left (s := X) (t := Y')) hX_fin
    rw [hdiff] at hsum
    omega
  calc (Y' ∪ Y'').ncard ≤ Y'.ncard + Y''.ncard := Set.ncard_union_le Y' Y''
    _ ≤ (X ∩ Y').ncard * (K.edgeSet.ncard - 1) + X'.ncard * (K.edgeSet.ncard - 1) :=
        Nat.add_le_add hY'_le hY''_le
    _ = ((X ∩ Y').ncard + X'.ncard) * (K.edgeSet.ncard - 1) := by rw [add_mul]
    _ = X.ncard * (K.edgeSet.ncard - 1) := by rw [hsplit]

/-- **Main theorem on edge representativeness of tadpole graphs** (`DOR-PR-E.TEX` lines 328–341):
if `K` is a tadpole graph (`IsTadpoleGraph K`), then for every (possibly infinite) graph `Γ`,
`repESym K Γ ≤ (|E(K)| - 1) * repE K Γ`. -/
theorem tadpole_repESym_le {V W : Type*} {K : SimpleGraph W} (hK : IsTadpoleGraph K)
    (Γ : SimpleGraph V) :
    repESym K Γ ≤ ((K.edgeSet.ncard - 1 : ℕ) : ℕ∞) * repE K Γ := by
  by_cases htop : repE K Γ = ⊤
  · have hpos : K.edgeSet.ncard - 1 ≠ 0 := by
      have h4 := hK.four_le_ncard_edgeSet
      omega
    rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr hpos)]
    exact le_top
  · obtain ⟨X, hX_trans, hX_eq⟩ := exists_isEdgeTransversal_encard_eq_repE_of_ne_top htop
    have hX_fin : X.Finite := Set.encard_ne_top_iff.mp (hX_eq ▸ htop)
    obtain ⟨Y, hY_fin, hY_sym, hY_le⟩ := hK.exists_symEdgeTransversal_le hX_fin hX_trans
    calc repESym K Γ ≤ Y.encard := hY_sym.repESym_le
      _ = (Y.ncard : ℕ∞) := hY_fin.cast_ncard_eq.symm
      _ ≤ ((X.ncard * (K.edgeSet.ncard - 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr hY_le
      _ = ((K.edgeSet.ncard - 1 : ℕ) : ℕ∞) * (X.ncard : ℕ∞) := by rw [Nat.cast_mul, mul_comm]
      _ = ((K.edgeSet.ncard - 1 : ℕ) : ℕ∞) * repE K Γ := by rw [hX_fin.cast_ncard_eq, hX_eq]

/-- **Every tadpole graph is not edge-costly** (`DOR-PR-E.TEX` lines 328–341):
for any `IsTadpoleGraph K`, `¬ IsEdgeCostly.{u} K` in every universe `u`. -/
theorem IsTadpoleGraph.not_isEdgeCostly.{u} {W : Type*} {K : SimpleGraph W}
    (hK : IsTadpoleGraph K) : ¬ IsEdgeCostly.{u} K :=
  not_isEdgeCostly_of_forall_repESym_le fun _ Γ ↦ tadpole_repESym_le hK Γ

/-- For `n ≥ 3`, `cycleGraph n` has exactly `n` edges. -/
theorem ncard_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).edgeSet.ncard = n := by
  have _ : NeZero n := ⟨by omega⟩
  have h11_ne_zero : (1 + 1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    omega
  have hbij : Fin n ≃ (cycleGraph n).edgeSet :=
    { toFun := fun i ↦ ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩
      invFun := fun ⟨e, _⟩ ↦
        if _heq : e.out.2 = e.out.1 + 1 then e.out.1 else e.out.2
      left_inv := fun i ↦ by
        have heq : s(s(i, i + 1).out.1, s(i, i + 1).out.2) = s(i, i + 1) := Quot.out_eq _
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hno : ¬ (i = i + 1 + 1) := fun heq' ↦
            h11_ne_zero (add_eq_left.mp (by rw [← add_assoc]; exact heq'.symm))
          simp [h1, h2, hno]
      right_inv := fun ⟨e, he⟩ ↦ by
        apply Subtype.ext
        have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : (cycleGraph n).Adj e.out.1 e.out.2 := by
          simpa only [← mem_edgeSet, hout] using he
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · simp only [h, ↓reduceDIte]
          rw [← h, hout]
        · have hno : ¬ e.out.2 = e.out.1 + 1 := fun h' ↦
            h11_ne_zero (add_eq_left.mp
              (by rw [← add_assoc]; exact (h'.trans (congrArg (· + 1) h)).symm))
          simp only [hno, ↓reduceDIte]
          rw [← h, Sym2.eq_swap, hout] }
  calc (cycleGraph n).edgeSet.ncard = Nat.card (cycleGraph n).edgeSet :=
        (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Fin n) := Nat.card_congr hbij.symm
    _ = n := Nat.card_fin n

/-- For `n ≥ 3`, the pan graph `panGraph n` has `n + 1` edges. -/
theorem ncard_edgeSet_panGraph {n : ℕ} (hn : 3 ≤ n) : (panGraph n).edgeSet.ncard = n + 1 := by
  have hTad := isTadpoleGraph_panGraph hn
  have hnb : (panGraph n).neighborSet none = {some ⟨0, by omega⟩} := by
    ext x
    cases x with
    | none => simp
    | some i => simp [Fin.ext_iff]
  have hv₀ : ((panGraph n).neighborSet none).ncard = 1 := by rw [hnb, Set.ncard_singleton]
  rw [hTad.ncard_edgeSet_eq hv₀]
  let f : ((panGraph n).induce ({none}ᶜ : Set (Option (Fin n)))) ≃g cycleGraph n :=
    { toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | some i, _ => i | none, hx => (hx rfl).elim
          invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
          left_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' {u v} := by
        rcases u with ⟨_ | i, hu⟩
        · exact (hu rfl).elim
        · rcases v with ⟨_ | j, hv⟩
          · exact (hv rfl).elim
          · exact panGraph_adj_some_some }
  have hcard : ((panGraph n).induce ({none}ᶜ : Set (Option (Fin n)))).edgeSet.ncard =
      (cycleGraph n).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr f.mapEdgeSet
  rw [hcard, ncard_edgeSet_cycleGraph hn]

/-- For `n ≥ 3`, `repESym (panGraph n) Γ ≤ n * repE (panGraph n) Γ` for every graph `Γ`. -/
theorem repESym_le_panGraph {V : Type*} {n : ℕ} (hn : 3 ≤ n) (Γ : SimpleGraph V) :
    repESym (panGraph n) Γ ≤ (n : ℕ∞) * repE (panGraph n) Γ := by
  have hle := tadpole_repESym_le (isTadpoleGraph_panGraph hn) Γ
  rwa [ncard_edgeSet_panGraph hn, Nat.add_sub_cancel] at hle

/-- Every pan graph `panGraph n` (`3 ≤ n`) is not edge-costly in any universe `u`. -/
theorem not_isEdgeCostly_panGraph.{u} {n : ℕ} (hn : 3 ≤ n) : ¬ IsEdgeCostly.{u} (panGraph n) :=
  (isTadpoleGraph_panGraph hn).not_isEdgeCostly

/-- The tailed triangle `panGraph 3` (Fig. 1 and Fig. 2 of `DOR-PR-E.TEX`) is not edge-costly in
any universe `u`. -/
theorem not_isEdgeCostly_panGraph_three.{u} : ¬ IsEdgeCostly.{u} (panGraph 3) :=
  not_isEdgeCostly_panGraph le_rfl

end MainTheorem

/-! ### 2. Self-Representativeness and Overlapping-Triangle Witnesses -/

section Witnesses

/-- The singleton tail edge `{s(none, some 0)}` of `panGraph 3` is a symmetric edge transversal of
`panGraph 3` in itself. -/
theorem isSymEdgeTransversal_panGraph_three_tail :
    IsSymEdgeTransversal (panGraph 3) (panGraph 3) {s(none, some 0)} := by
  have h_edge : s(none, some (0 : Fin 3)) ∈ (panGraph 3).edgeSet :=
    panGraph_adj_none_some.mpr rfl
  have hsub : ({s(none, some (0 : Fin 3))} : Set (Sym2 (Option (Fin 3)))) ⊆
      (panGraph 3).edgeSet := Set.singleton_subset_iff.mpr h_edge
  have hfix : ∀ φ : panGraph 3 ≃g panGraph 3, φ none = none ∧ φ (some 0) = some 0 := by
    intro φ
    have hnone_nb : ((panGraph 3).neighborSet (φ none)).ncard = 1 := by
      rw [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]
      have hnb : (panGraph 3).neighborSet none = {some 0} := by
        ext x
        cases x with
        | none => simp
        | some i => simp [panGraph_adj_none_some, Fin.val_eq_zero_iff]
      rw [hnb, Set.ncard_singleton]
    have hφ_none : φ none = none := by
      cases h : φ none with
      | none => rfl
      | some i =>
        exfalso
        have hsub_i : Option.some '' (cycleGraph 3).neighborSet i ⊆
            (panGraph 3).neighborSet (some i) := by
          rintro _ ⟨j, hj, rfl⟩
          exact panGraph_adj_some_some.mpr ((mem_neighborSet _ _ _).mp hj)
        have hle := Set.ncard_le_ncard hsub_i (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ (@Option.some_injective (Fin 3)),
          SimpleGraph.ncard_neighborSet, cycleGraph_degree_three_le] at hle
        rw [h] at hnone_nb
        omega
    have hadj : (panGraph 3).Adj none (φ (some 0)) := by
      rw [← hφ_none]
      exact φ.map_rel_iff.mpr (panGraph_adj_none_some.mpr rfl)
    have hφ_zero : φ (some 0) = some 0 := by
      cases h : φ (some 0) with
      | none => rw [h] at hadj; exact (panGraph_adj_none_none hadj).elim
      | some i => rw [h] at hadj; exact congrArg some (Fin.ext (panGraph_adj_none_some.mp hadj))
    exact ⟨hφ_none, hφ_zero⟩
  refine isSymEdgeTransversal_iff.mpr
    ⟨isEdgeTransversal_iff.mpr ⟨hsub, fun S ⟨e⟩ ↦ ?_⟩, ?_⟩
  · have hcard : S.edgeSet.ncard = (panGraph 3).edgeSet.ncard := by
      rw [← S.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Nat.card_coe_set_eq S.coe.edgeSet, ← Nat.card_coe_set_eq (panGraph 3).edgeSet]
      exact Nat.card_congr e.mapEdgeSet
    have he_eq : S.edgeSet = (panGraph 3).edgeSet :=
      Set.eq_of_subset_of_ncard_le S.edgeSet_subset hcard.ge (Set.toFinite _)
    exact ⟨s(none, some 0), Set.mem_singleton _, he_eq ▸ h_edge⟩
  · rw [isAutInvariantEdges_iff_forall_mem]
    refine ⟨hsub, fun φ e he ↦ ?_⟩
    rw [Set.mem_singleton_iff] at he
    subst he
    simp [(hfix φ).1, (hfix φ).2]

/-- Edge representativeness of `panGraph 3` in itself equals `1`. -/
theorem repE_panGraph_three_self : repE (panGraph 3) (panGraph 3) = 1 := by
  have hle : repE (panGraph 3) (panGraph 3) ≤ 1 := by
    simpa using (isSymEdgeTransversal_iff.mp isSymEdgeTransversal_panGraph_three_tail).1.repE_le
  have hge : 1 ≤ repE (panGraph 3) (panGraph 3) := by
    refine le_repE_iff.mpr fun X hX ↦ ?_
    obtain ⟨e, heX, _⟩ := (isEdgeTransversal_iff.mp hX).2 ⊤ ⟨Subgraph.topIso⟩
    exact Set.one_le_encard_iff_nonempty.mpr ⟨e, heX⟩
  exact le_antisymm hle hge

/-- Symmetric edge representativeness of `panGraph 3` in itself equals `1`. -/
theorem repESym_panGraph_three_self : repESym (panGraph 3) (panGraph 3) = 1 :=
  le_antisymm (by simpa using isSymEdgeTransversal_panGraph_three_tail.repESym_le)
    (repE_panGraph_three_self ▸ repE_le_repESym _ _)

/-- Six-vertex overlapping-triangle witness graph: `diamondGraph` on `{0, 1, 2, 3}` with two
pendant tails `0-4` and `2-5`, containing overlapping `C₃` cores `{0, 1, 2}` and `{0, 2, 3}` and
multiple `panGraph 3` copies, all hit by the single `(Aut)`-invariant shared bridge `{s(0, 2)}`. -/
def diamondTailGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (match u, v with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0
    | 0, 3 | 3, 0 | 2, 3 | 3, 2 | 0, 4 | 4, 0 | 2, 5 | 5, 2 => true
    | _, _ => false) = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional expansion of `diamondTailGraph`. -/
theorem diamondTailGraph_def :
    diamondTailGraph =
      { Adj := fun u v ↦
          (match u, v with
          | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0
          | 0, 3 | 3, 0 | 2, 3 | 3, 2 | 0, 4 | 4, 0 | 2, 5 | 5, 2 => true
          | _, _ => false) = true
        symm := ⟨fun u v h ↦ by revert u v h; decide⟩
        loopless := ⟨fun u h ↦ by revert u h; decide⟩ } := by rfl

private def dtAdjBool (u v : Fin 6) : Bool :=
  match u, v with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0
  | 0, 3 | 3, 0 | 2, 3 | 3, 2 | 0, 4 | 4, 0 | 2, 5 | 5, 2 => true
  | _, _ => false

private lemma diamondTailGraph_adj_iff (u v : Fin 6) :
    diamondTailGraph.Adj u v ↔ dtAdjBool u v = true :=
  Iff.rfl

private lemma degree_diamondTailGraph (v : Fin 6) :
    (diamondTailGraph.neighborSet v).ncard =
      match v with | 0 | 2 => 4 | 1 | 3 => 2 | 4 | 5 => 1 := by
  have hnb0 : diamondTailGraph.neighborSet 0 = {1, 2, 3, 4} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  have hnb1 : diamondTailGraph.neighborSet 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  have hnb2 : diamondTailGraph.neighborSet 2 = {0, 1, 3, 5} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  have hnb3 : diamondTailGraph.neighborSet 3 = {0, 2} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  have hnb4 : diamondTailGraph.neighborSet 4 = {0} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  have hnb5 : diamondTailGraph.neighborSet 5 = {2} := by
    ext x; fin_cases x <;> simp [diamondTailGraph]
  fin_cases v
  · change (diamondTailGraph.neighborSet 0).ncard = 4
    rw [hnb0, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  · change (diamondTailGraph.neighborSet 1).ncard = 2
    rw [hnb1, Set.ncard_pair (by decide)]
  · change (diamondTailGraph.neighborSet 2).ncard = 4
    rw [hnb2, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_pair (by decide)]
  · change (diamondTailGraph.neighborSet 3).ncard = 2
    rw [hnb3, Set.ncard_pair (by decide)]
  · change (diamondTailGraph.neighborSet 4).ncard = 1
    rw [hnb4, Set.ncard_singleton]
  · change (diamondTailGraph.neighborSet 5).ncard = 1
    rw [hnb5, Set.ncard_singleton]

/-- Intended-domain joint witness: on `diamondTailGraph`, `panGraph 3` admits two distinct
overlapping `C₃` cores `{0, 1, 2}` and `{0, 2, 3}`, `repE (panGraph 3) diamondTailGraph = 1`,
`repESym (panGraph 3) diamondTailGraph = 1`, and the tadpole bound `1 ≤ 3 * 1` holds. -/
theorem witness_tadpole_overlapping_triangles :
    (∃ K' K'' : diamondTailGraph.Subgraph,
      Nonempty (K'.coe ≃g cycleGraph 3) ∧ Nonempty (K''.coe ≃g cycleGraph 3) ∧
      K'.verts ≠ K''.verts ∧ (K'.verts ∩ K''.verts).Nonempty) ∧
    repE (panGraph 3) diamondTailGraph = 1 ∧
    repESym (panGraph 3) diamondTailGraph = 1 ∧
    repESym (panGraph 3) diamondTailGraph ≤
      ((panGraph 3).edgeSet.ncard - 1 : ℕ) * repE (panGraph 3) diamondTailGraph := by
  have hK' : ∃ K' : diamondTailGraph.Subgraph,
      Nonempty (K'.coe ≃g cycleGraph 3) ∧ K'.verts = {0, 1, 2} := by
    let f : cycleGraph 3 →g diamondTailGraph :=
      { toFun := fun | 0 => 0 | 1 => 1 | 2 => 2
        map_rel' := by
          intro a b hab
          rw [diamondTailGraph_adj_iff]
          fin_cases a <;> fin_cases b <;> first | exact rfl | exact absurd hab (by decide) }
    have hf : Function.Injective f := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    let c : (cycleGraph 3).Copy diamondTailGraph := ⟨f, hf⟩
    refine ⟨c.toSubgraph, copy_nonempty_coe_iso_toSubgraph c, ?_⟩
    rw [copy_toSubgraph_verts]
    ext x
    fin_cases x <;> simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    · exact Iff.intro (fun _ ↦ Or.inl rfl) (fun _ ↦ ⟨0, rfl⟩)
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inl rfl)) (fun _ ↦ ⟨1, rfl⟩)
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inr rfl)) (fun _ ↦ ⟨2, rfl⟩)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
  have hK'' : ∃ K'' : diamondTailGraph.Subgraph,
      Nonempty (K''.coe ≃g cycleGraph 3) ∧ K''.verts = {0, 2, 3} := by
    let f : cycleGraph 3 →g diamondTailGraph :=
      { toFun := fun | 0 => 0 | 1 => 2 | 2 => 3
        map_rel' := by
          intro a b hab
          rw [diamondTailGraph_adj_iff]
          fin_cases a <;> fin_cases b <;> first | exact rfl | exact absurd hab (by decide) }
    have hf : Function.Injective f := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    let c : (cycleGraph 3).Copy diamondTailGraph := ⟨f, hf⟩
    refine ⟨c.toSubgraph, copy_nonempty_coe_iso_toSubgraph c, ?_⟩
    rw [copy_toSubgraph_verts]
    ext x
    fin_cases x <;> simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    · exact Iff.intro (fun _ ↦ Or.inl rfl) (fun _ ↦ ⟨0, rfl⟩)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inl rfl)) (fun _ ↦ ⟨1, rfl⟩)
    · exact Iff.intro (fun _ ↦ Or.inr (Or.inr rfl)) (fun _ ↦ ⟨2, rfl⟩)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
    · exact Iff.intro (fun ⟨y, hy⟩ ↦ by fin_cases y <;> cases hy)
        (fun h ↦ by rcases h with h | h | h <;> cases h)
  obtain ⟨K', hK'_iso, hK'_v⟩ := hK'
  obtain ⟨K'', hK''_iso, hK''_v⟩ := hK''
  have hne_v : K'.verts ≠ K''.verts := fun h ↦ by
    have h1 : (1 : Fin 6) ∈ K''.verts := h ▸ (hK'_v ▸ by simp)
    rw [hK''_v] at h1; simp at h1
  have hinter_v : (K'.verts ∩ K''.verts).Nonempty := ⟨0, hK'_v ▸ by simp, hK''_v ▸ by simp⟩
  have hcopy_pan : Nonempty ((panGraph 3).Copy diamondTailGraph) := by
    let f : panGraph 3 →g diamondTailGraph :=
      { toFun := fun | none => 4 | some 0 => 0 | some 1 => 1 | some 2 => 2
        map_rel' := by
          rintro (_ | a) (_ | b) hab
          · exact False.elim (panGraph_adj_none_none hab)
          · have hb0 : b = 0 := Fin.ext (panGraph_adj_none_some.mp hab)
            rw [hb0]; rfl
          · have ha0 : a = 0 := Fin.ext (panGraph_adj_some_none.mp hab)
            rw [ha0]; rfl
          · rw [panGraph_adj_some_some] at hab
            rw [diamondTailGraph_adj_iff]
            fin_cases a <;> fin_cases b <;> first | exact rfl | exact absurd hab (by decide) }
    have hf : Function.Injective f := fun a b h ↦ by
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · fin_cases b <;> exact absurd h (by decide)
      · fin_cases a <;> exact absurd h (by decide)
      · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    exact ⟨⟨f, hf⟩⟩
  have hno_tri_bool : ∀ a b c : Fin 6,
      dtAdjBool a b = true → s(a, b) ≠ s(0, 2) →
      dtAdjBool b c = true → s(b, c) ≠ s(0, 2) →
      dtAdjBool a c = true → s(a, c) ≠ s(0, 2) → False := by
    decide
  have hno_tri : ∀ a b c : Fin 6,
      (diamondTailGraph.deleteEdges {s(0, 2)}).Adj a b →
      (diamondTailGraph.deleteEdges {s(0, 2)}).Adj b c →
      (diamondTailGraph.deleteEdges {s(0, 2)}).Adj a c → False := by
    intro a b c hab hbc hac
    rw [deleteEdges_adj, Set.mem_singleton_iff, diamondTailGraph_adj_iff] at hab hbc hac
    exact hno_tri_bool a b c hab.1 hab.2 hbc.1 hbc.2 hac.1 hac.2
  have hfree : (panGraph 3).Free (diamondTailGraph.deleteEdges {s(0, 2)}) := by
    rintro ⟨f⟩
    exact hno_tri (f (some 0)) (f (some 1)) (f (some 2))
      (f.toHom.map_adj (panGraph_adj_some_some.mpr (TauCeti.cycleGraph_adj_add_one le_rfl 0)))
      (f.toHom.map_adj (panGraph_adj_some_some.mpr (TauCeti.cycleGraph_adj_add_one le_rfl 1)))
      (f.toHom.map_adj (panGraph_adj_some_some.mpr (TauCeti.cycleGraph_adj_add_one le_rfl 2)).symm)
  have hsym_edge : IsSymEdgeTransversal (panGraph 3) diamondTailGraph {s(0, 2)} := by
    rw [isSymEdgeTransversal_iff_free_deleteEdges, isAutInvariantEdges_iff_forall_mem]
    refine ⟨hfree, Set.singleton_subset_iff.mpr (by simp [diamondTailGraph]),
      fun φ e he ↦ ?_⟩
    rw [Set.mem_singleton_iff] at he
    subst he
    have hdeg : ∀ v : Fin 6, (diamondTailGraph.neighborSet (φ v)).ncard =
        (diamondTailGraph.neighborSet v).ncard := fun v ↦ by
      rw [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]
    have h02_mem : ∀ v : Fin 6, (diamondTailGraph.neighborSet v).ncard = 4 → v = 0 ∨ v = 2 := by
      intro v hv
      rw [degree_diamondTailGraph] at hv
      fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv (by decide)
    have h0 := h02_mem (φ 0) (by rw [hdeg 0, degree_diamondTailGraph])
    have h2 := h02_mem (φ 2) (by rw [hdeg 2, degree_diamondTailGraph])
    have hne : φ 0 ≠ φ 2 := fun h ↦ absurd (φ.injective h) (by decide)
    rw [Set.mem_singleton_iff, Sym2.map_mk, Sym2.eq_iff]
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · exact (hne (h0.trans h2.symm)).elim
    · exact Or.inl ⟨h0, h2⟩
    · exact Or.inr ⟨h0, h2⟩
    · exact (hne (h0.trans h2.symm)).elim
  have hrep1 : repE (panGraph 3) diamondTailGraph = 1 := by
    have hle : repE (panGraph 3) diamondTailGraph ≤ 1 := by
      simpa using (isSymEdgeTransversal_iff.mp hsym_edge).1.repE_le
    have hge : 1 ≤ repE (panGraph 3) diamondTailGraph := le_repE_iff.mpr fun X hX ↦ by
      obtain ⟨f⟩ := hcopy_pan
      obtain ⟨e, heX, _⟩ := (isEdgeTransversal_iff_forall_copy.mp hX).2 f
      exact Set.one_le_encard_iff_nonempty.mpr ⟨e, heX⟩
    exact le_antisymm hle hge
  have hsym1 : repESym (panGraph 3) diamondTailGraph = 1 :=
    le_antisymm (by simpa using hsym_edge.repESym_le) (hrep1 ▸ repE_le_repESym _ _)
  exact ⟨⟨K', K'', hK'_iso, hK''_iso, hne_v, hinter_v⟩, hrep1, hsym1,
    tadpole_repESym_le isTadpoleGraph_panGraph_three diamondTailGraph⟩

private def disjointK2Graph.{u} (n : ℕ) : SimpleGraph (ULift.{u} (Fin n × Fin 2)) where
  Adj p q := p.down.1 = q.down.1 ∧ p.down.2 ≠ q.down.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma disjointK2Graph_adj.{u} {n : ℕ} {p q : ULift.{u} (Fin n × Fin 2)} :
    (disjointK2Graph.{u} n).Adj p q ↔ p.down.1 = q.down.1 ∧ p.down.2 ≠ q.down.2 :=
  Iff.rfl

private lemma top_fin_two_edgeSet :
    (⊤ : SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), 1)} := by
  ext e
  refine Sym2.inductionOn e fun a b ↦ ?_
  simp only [mem_edgeSet, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  revert a b
  decide

private lemma top_fin_two_ncard_edgeSet :
    (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  rw [top_fin_two_edgeSet, Set.ncard_singleton]

private lemma top_fin_two_ne_bot : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ :=
  ne_bot_iff_exists_adj.mpr ⟨0, 1, (top_adj (0 : Fin 2) 1).mpr (by decide)⟩

private lemma disjointK2Graph_edgeSet.{u} (n : ℕ) :
    (disjointK2Graph.{u} n).edgeSet =
      Set.range (fun i : Fin n ↦
        s(ULift.up.{u} (i, (0 : Fin 2)), ULift.up.{u} (i, (1 : Fin 2)))) := by
  ext e
  refine Sym2.inductionOn e fun p q ↦ ?_
  rcases p with ⟨⟨i, a⟩⟩
  rcases q with ⟨⟨j, b⟩⟩
  rw [mem_edgeSet, disjointK2Graph_adj, Set.mem_range]
  dsimp only
  constructor
  · rintro ⟨hij, hab⟩
    subst hij
    refine ⟨i, ?_⟩
    rw [Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
  · rintro ⟨k, hk⟩
    rw [Sym2.eq_iff] at hk
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : k = i := congrArg (fun x ↦ x.down.1) h1
      have hj : k = j := congrArg (fun x ↦ x.down.1) h2
      have ha : (0 : Fin 2) = a := congrArg (fun x ↦ x.down.2) h1
      have hb : (1 : Fin 2) = b := congrArg (fun x ↦ x.down.2) h2
      exact ⟨hi.symm.trans hj, by rw [← ha, ← hb]; decide⟩
    · have hj : k = j := congrArg (fun x ↦ x.down.1) h1
      have hi : k = i := congrArg (fun x ↦ x.down.1) h2
      have hb : (0 : Fin 2) = b := congrArg (fun x ↦ x.down.2) h1
      have ha : (1 : Fin 2) = a := congrArg (fun x ↦ x.down.2) h2
      exact ⟨hi.symm.trans hj, by rw [← ha, ← hb]; decide⟩

private lemma disjointK2Graph_edgeSet_encard.{u} (n : ℕ) :
    (disjointK2Graph.{u} n).edgeSet.encard = (n : ℕ∞) := by
  have hinj : Function.Injective
      (fun i : Fin n ↦ s(ULift.up.{u} (i, (0 : Fin 2)), ULift.up.{u} (i, (1 : Fin 2)))) := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg (fun x ↦ x.down.1) h1
    · have h01 : (0 : Fin 2) = 1 := congrArg (fun x ↦ x.down.2) h1
      exact absurd h01 (by decide)
  rw [disjointK2Graph_edgeSet, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private def disjointK2Graph_copy.{u} (n : ℕ) (i : Fin n) :
    (⊤ : SimpleGraph (Fin 2)).Copy (disjointK2Graph.{u} n) where
  toHom :=
    { toFun := fun a ↦ ULift.up (i, a)
      map_rel' := fun {a b} hab ↦ ⟨rfl, (top_adj a b).mp hab⟩ }
  injective' := fun _ _ hab ↦ congrArg (fun x ↦ x.down.2) hab

private lemma disjointK2Graph_copy_apply.{u} (n : ℕ) (i : Fin n) (a : Fin 2) :
    disjointK2Graph_copy.{u} n i a = ULift.up (i, a) := rfl

/-- Positive non-vacuity witness for `IsEdgeCostly`: the complete graph `K₂`
(`⊤ : SimpleGraph (Fin 2)`) is edge-costly in every universe `u`, witnessed for each `m : ℤ` by
`m.toNat` disjoint copies of `K₂` on `ULift.{u} (Fin m.toNat × Fin 2)`. -/
theorem isEdgeCostly_top_fin_two.{u} : IsEdgeCostly.{u} (⊤ : SimpleGraph (Fin 2)) := by
  rw [isEdgeCostly_iff]
  intro m
  let Γ : SimpleGraph (ULift.{u} (Fin m.toNat × Fin 2)) := disjointK2Graph.{u} m.toNat
  have hrepE_ge : (m.toNat : ℕ∞) ≤ repE (⊤ : SimpleGraph (Fin 2)) Γ := by
    rw [le_repE_iff]
    intro X hX
    have hX_forall := (isEdgeTransversal_iff_forall_copy.mp hX).2
    have hsub : Γ.edgeSet ⊆ X := by
      rw [disjointK2Graph_edgeSet]
      rintro _ ⟨i, rfl⟩
      obtain ⟨e, heX, ⟨e₀, he₀, he_eq⟩⟩ := hX_forall (disjointK2Graph_copy.{u} m.toNat i)
      rw [top_fin_two_edgeSet, Set.mem_singleton_iff] at he₀
      subst he₀
      rw [Sym2.map_mk, disjointK2Graph_copy_apply, disjointK2Graph_copy_apply] at he_eq
      dsimp only
      exact he_eq ▸ heX
    calc (m.toNat : ℕ∞) = Γ.edgeSet.encard := (disjointK2Graph_edgeSet_encard m.toNat).symm
      _ ≤ X.encard := Set.encard_le_encard hsub
  have hsym_le : repESym (⊤ : SimpleGraph (Fin 2)) Γ ≤ (m.toNat : ℕ∞) := by
    calc repESym (⊤ : SimpleGraph (Fin 2)) Γ ≤ Γ.edgeSet.encard :=
          (isSymEdgeTransversal_edgeSet_of_ne_bot top_fin_two_ne_bot).repESym_le
      _ = (m.toNat : ℕ∞) := disjointK2Graph_edgeSet_encard m.toNat
  have hle : repE (⊤ : SimpleGraph (Fin 2)) Γ ≤ repESym (⊤ : SimpleGraph (Fin 2)) Γ :=
    repE_le_repESym _ _
  refine ⟨ULift.{u} (Fin m.toNat × Fin 2), Γ, m.toNat,
    le_antisymm (hle.trans hsym_le) hrepE_ge, ?_, ?_⟩
  · rw [top_fin_two_ncard_edgeSet, mul_one]
    exact le_antisymm hsym_le (hrepE_ge.trans hle)
  · rw [top_fin_two_ncard_edgeSet, mul_one]
    omega

end Witnesses

end Papers.arxiv_2306_11883
