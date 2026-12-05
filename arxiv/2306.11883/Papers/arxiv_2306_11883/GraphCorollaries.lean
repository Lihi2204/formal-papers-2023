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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2306_11883.GraphAPI
public import Papers.arxiv_2306_11883.MultipleRepresentatives
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph-Theoretic Corollaries of Theorem KL and 100-Cycle Examples (`arXiv:2306.11883v3`)

Formalizes the graph-theoretic corollaries and `100`-cycle examples from Section 1 of
Klyachko–Terekhov (`DOR-PR-E.TEX`):

1. **Corollary KL `(v)` and `(e)` (`[KL21]`, `DOR-PR-E.TEX` lines 221–247)**:
   - `theoremKL_vertexTransversal`: any finite vertex transversal `X` of copies of a finite graph
     `K` in `Γ` yields an `(Aut Γ)`-invariant finite vertex transversal `Y` with
     `Y.ncard ≤ X.ncard * Nat.card W`.
   - `theoremKL_edgeTransversal`: any finite edge transversal `X` of copies of a finite graph `K` in
     `Γ` yields an `(Aut Γ)`-invariant finite edge transversal `Y` with
     `Y.ncard ≤ X.ncard * K.edgeSet.ncard`.
   - `repESym_le_edgeCount_mul_repE`: the `ℕ∞` inequality
     `repESym K Γ ≤ (K.edgeSet.ncard : ℕ∞) * repE K Γ` for any finite graph `K ≠ ⊥`.
2. **100-Cycle Examples (`DOR-PR-E.TEX` lines 68–80 and 143–146)**:
   - `hundredCycle_one_multiple`: `k = 1` bound `Y.ncard ≤ 100 * X.ncard`.
   - `hundredCycle_one_multiple_sharp`: sharpness of `100 * n` via `n` disjoint `100`-cycles.
   - `hundredCycle_two_multiple_repaired`: both the `1`-multiple invariant transversal bound
     `Y.ncard ≤ 50 * X.ncard` (from `symmetrizeMultiRep_spec` at `k = 2, m = 100`) and the sharp
     `2`-multiple invariant bound `Y.ncard ≤ 99 * X.ncard` (from `exists_k_multiple_invariant_rep`
     at `k = 2, m = 100`).

## Main declarations

- `Papers.«arxiv-2306.11883».theoremKL_vertexTransversal`
- `Papers.«arxiv-2306.11883».theoremKL_edgeTransversal`
- `Papers.«arxiv-2306.11883».repESym_le_edgeCount_mul_repE`
- `Papers.«arxiv-2306.11883».hundredCycle_one_multiple`
- `Papers.«arxiv-2306.11883».hundredCycle_one_multiple_sharp`
- `Papers.«arxiv-2306.11883».hundredCycle_two_multiple_repaired`
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph
open scoped Pointwise

/-! ### 1. Corollary KL `(v)` and `(e)` -/

section CorollaryKL

variable {V W : Type*}

private lemma map_subgraph_iso {G : SimpleGraph V} {K : SimpleGraph W} (S : G.Subgraph)
    (e : S.coe ≃g K) (φ : G ≃g G) :
    Nonempty ((S.map φ.toHom).coe ≃g K) := by
  let ψ : (S.map φ.toHom).coe ≃g S.coe :=
    { toEquiv :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
            obtain ⟨x, hx, hxy⟩ := hy
            simpa [← hxy] using hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, x, hx, rfl⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y)
          right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x) }
      map_rel_iff' := by
        rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
        change S.Adj (φ.symm y₁) (φ.symm y₂) ↔ (S.map φ.toHom).Adj y₁ y₂
        simp only [Subgraph.map, Relation.Map]
        constructor
        · intro hadj
          exact ⟨φ.symm y₁, φ.symm y₂, hadj, φ.apply_symm_apply y₁, φ.apply_symm_apply y₂⟩
        · rintro ⟨a, b, hadj, ha, hb⟩
          simpa [← ha, ← hb] using hadj }
  exact ⟨ψ.trans e⟩

private lemma subgraph_verts_family_invariant {K : SimpleGraph W} (Γ : SimpleGraph V) :
    @IsFamilyInvariant (Γ ≃g Γ) V _ (autVertexAction Γ)
      {A : Set V | ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g K) ∧ S.verts = A} := by
  let _ : MulAction (Γ ≃g Γ) V := autVertexAction Γ
  rw [isFamilyInvariant_def]
  rintro φ _ ⟨S, ⟨e⟩, rfl⟩
  refine ⟨S.map φ.toHom, map_subgraph_iso S e φ, ?_⟩
  ext x
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgraph.map_verts, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change φ.symm (φ y) ∈ S.verts
    simpa using hy
  · intro hx
    exact ⟨φ.symm x, hx, φ.apply_symm_apply x⟩

private lemma subgraph_verts_finite_ncard {K : SimpleGraph W} [Finite W] {Γ : SimpleGraph V}
    {A : Set V}
    (hA : A ∈ {A : Set V | ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g K) ∧ S.verts = A}) :
    A.Finite ∧ A.ncard = Nat.card W := by
  rcases hA with ⟨S, ⟨e⟩, rfl⟩
  have heq : S.verts ≃ W := e.toEquiv
  have hfin : S.verts.Finite := Set.finite_coe_iff.mp (Finite.of_equiv W heq.symm)
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr heq]

/-- **Corollary KL `(v)` (`[KL21]`, `DOR-PR-E.TEX` lines 221–234)**:
for any graph `Γ` and finite graph `K`, if `X` is a finite vertex transversal of `K` in `Γ`, then
there exists an `(Aut Γ)`-invariant finite vertex transversal `Y` of `K` in `Γ` with
`Y.ncard ≤ X.ncard * Nat.card W`. -/
theorem theoremKL_vertexTransversal {K : SimpleGraph W} [Finite W] {Γ : SimpleGraph V}
    {X : Set V} (hX_fin : X.Finite) (hX_trans : IsVertexTransversal K Γ X) :
    ∃ Y : Set V, Y.Finite ∧ IsAutInvariantVertices Γ Y ∧ IsVertexTransversal K Γ Y ∧
      Y.ncard ≤ X.ncard * Nat.card W := by
  let _ : MulAction (Γ ≃g Γ) V := autVertexAction Γ
  let ℱ : Set (Set V) := {A : Set V | ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g K) ∧ S.verts = A}
  have hℱ_inv : IsFamilyInvariant (Γ ≃g Γ) ℱ := subgraph_verts_family_invariant Γ
  have hℱ_fin : ∀ A ∈ ℱ, A.Finite := fun A hA ↦ (subgraph_verts_finite_ncard hA).1
  have hℱ_bdd : BddAbove (Set.ncard '' ℱ) :=
    ⟨Nat.card W, fun _ ⟨A, hA, h⟩ ↦ h ▸ (subgraph_verts_finite_ncard hA).2.le⟩
  have hX_rep : IsMultipleRepSystem 1 ℱ X := by
    rw [isMultipleRepSystem_iff]
    rintro _ ⟨S, hS, rfl⟩
    rw [Nat.succ_le_iff, Set.ncard_pos ((hℱ_fin _ ⟨S, hS, rfl⟩).subset Set.inter_subset_right)]
    exact (isVertexTransversal_iff.mp hX_trans) S hS
  obtain ⟨Y, hY_fin, hY_inv, hY_rep, _, hY_card⟩ :=
    theoremKL hℱ_inv hℱ_fin hℱ_bdd hX_fin hX_rep
  have hY_aut : IsAutInvariantVertices Γ Y := by
    rw [isAutInvariantVertices_iff_mem_iff]
    intro φ v
    exact (isInvariantSet_iff_mem_iff.mp hY_inv) φ v
  have hY_trans : IsVertexTransversal K Γ Y := by
    rw [isVertexTransversal_iff]
    intro S hS
    have h1 := (isMultipleRepSystem_iff.mp hY_rep) S.verts ⟨S, hS, rfl⟩
    rwa [Nat.succ_le_iff, Set.ncard_pos ((hℱ_fin _ ⟨S, hS, rfl⟩).subset Set.inter_subset_right)]
      at h1
  have hmax_le : maxCard ℱ ≤ Nat.card W :=
    maxCard_le_of_forall fun A hA ↦ (subgraph_verts_finite_ncard hA).2.le
  exact ⟨Y, hY_fin, hY_aut, hY_trans, hY_card.trans (Nat.mul_le_mul_left X.ncard hmax_le)⟩

/-- **Corollary KL `(e)` (`[KL21]`, `DOR-PR-E.TEX` lines 235–247)**:
for any graph `Γ` and finite graph `K`, if `X` is a finite edge transversal of `K` in `Γ`, then
there exists an `(Aut Γ)`-invariant finite edge transversal `Y` of `K` in `Γ` with
`Y.ncard ≤ X.ncard * K.edgeSet.ncard`. -/
theorem theoremKL_edgeTransversal {K : SimpleGraph W} [Finite W] {Γ : SimpleGraph V}
    {X : Set (Sym2 V)} (hX_fin : X.Finite) (hX_trans : IsEdgeTransversal K Γ X) :
    ∃ Y : Set (Sym2 V), Y.Finite ∧ IsAutInvariantEdges Γ Y ∧ IsEdgeTransversal K Γ Y ∧
      Y.ncard ≤ X.ncard * K.edgeSet.ncard := by
  let _ : MulAction (Γ ≃g Γ) Γ.edgeSet := autEdgeAction Γ
  let ℱ : Set (Set Γ.edgeSet) :=
    {A : Set Γ.edgeSet | ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g K) ∧
      (Subtype.val ⁻¹' S.edgeSet : Set Γ.edgeSet) = A}
  have hℱ_inv : IsFamilyInvariant (Γ ≃g Γ) ℱ := by
    rw [isFamilyInvariant_def]
    rintro φ _ ⟨S, ⟨e⟩, rfl⟩
    refine ⟨S.map φ.toHom, map_subgraph_iso S e φ, ?_⟩
    ext ⟨a, ha⟩
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Subgraph.edgeSet_map,
      Set.mem_image]
    constructor
    · rintro ⟨e', he', heq⟩
      have he_inv : (φ⁻¹ • (⟨a, ha⟩ : Γ.edgeSet)).1 = e' := by
        change Sym2.map ⇑(φ.symm) a = e'
        rw [← heq, Sym2.map_map]
        have hcomp : (⇑φ.symm ∘ ⇑φ.toHom : V → V) = id := funext φ.symm_apply_apply
        rw [hcomp, Sym2.map_id]
        rfl
      exact he_inv ▸ he'
    · intro ha'
      have he_eq : Sym2.map ⇑φ.toHom (φ⁻¹ • (⟨a, ha⟩ : Γ.edgeSet)).1 = a := by
        change Sym2.map ⇑φ (Sym2.map ⇑φ.symm a) = a
        rw [Sym2.map_map]
        have hcomp : (⇑φ ∘ ⇑φ.symm : V → V) = id := funext φ.apply_symm_apply
        rw [hcomp, Sym2.map_id]
        rfl
      exact ⟨(φ⁻¹ • (⟨a, ha⟩ : Γ.edgeSet)).1, ha', he_eq⟩
  have hℱ_card : ∀ A ∈ ℱ, A.Finite ∧ A.ncard = K.edgeSet.ncard := by
    rintro _ ⟨S, ⟨e⟩, rfl⟩
    have himg1 : (Subtype.val : Γ.edgeSet → Sym2 V) '' (Subtype.val ⁻¹' S.edgeSet) = S.edgeSet := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      exact S.edgeSet_subset
    have himg2 : Sym2.map (Subtype.val : S.verts → V) '' S.coe.edgeSet = S.edgeSet :=
      S.image_coe_edgeSet_coe
    have hcard_S : S.edgeSet.ncard = K.edgeSet.ncard := by
      rw [← himg2, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Nat.card_coe_set_eq S.coe.edgeSet, ← Nat.card_coe_set_eq K.edgeSet]
      exact Nat.card_congr e.mapEdgeSet
    have _ : Finite S.verts := Finite.of_equiv W e.toEquiv.symm
    have hfin_S : S.edgeSet.Finite := by
      rw [← himg2]
      exact (Set.toFinite S.coe.edgeSet).image _
    have hfin_pre : (Subtype.val ⁻¹' S.edgeSet : Set Γ.edgeSet).Finite :=
      hfin_S.preimage Subtype.val_injective.injOn
    refine ⟨hfin_pre, ?_⟩
    rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' S.edgeSet) Subtype.val_injective,
      himg1, hcard_S]
  have hℱ_fin : ∀ A ∈ ℱ, A.Finite := fun A hA ↦ (hℱ_card A hA).1
  have hℱ_bdd : BddAbove (Set.ncard '' ℱ) :=
    ⟨K.edgeSet.ncard, fun _ ⟨A, hA, h⟩ ↦ h ▸ (hℱ_card A hA).2.le⟩
  obtain ⟨hX_sub, hX_hits⟩ := isEdgeTransversal_iff.mp hX_trans
  let X' : Set Γ.edgeSet := Subtype.val ⁻¹' X
  have hX'_fin : X'.Finite := hX_fin.preimage Subtype.val_injective.injOn
  have hX'_card : X'.ncard = X.ncard := by
    have himg : Subtype.val '' X' = X := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      exact hX_sub
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hX'_rep : IsMultipleRepSystem 1 ℱ X' := by
    rw [isMultipleRepSystem_iff]
    rintro _ ⟨S, hS, rfl⟩
    rw [Nat.succ_le_iff, Set.ncard_pos ((hℱ_fin _ ⟨S, hS, rfl⟩).subset Set.inter_subset_right)]
    obtain ⟨e, heX, heS⟩ := hX_hits S hS
    exact ⟨⟨e, S.edgeSet_subset heS⟩, heX, heS⟩
  obtain ⟨Y', hY'_fin, hY'_inv, hY'_rep, _, hY'_card⟩ :=
    theoremKL hℱ_inv hℱ_fin hℱ_bdd hX'_fin hX'_rep
  let Y : Set (Sym2 V) := Subtype.val '' Y'
  have hY_fin : Y.Finite := hY'_fin.image Subtype.val
  have hY_card : Y.ncard = Y'.ncard := Set.ncard_image_of_injective Y' Subtype.val_injective
  have hY_sub : Y ⊆ Γ.edgeSet := fun _ ⟨e, _, heq⟩ ↦ heq ▸ e.2
  have hY_aut : IsAutInvariantEdges Γ Y := by
    rw [isAutInvariantEdges_iff_forall_mem]
    refine ⟨hY_sub, fun φ _ ⟨e, heY', heq⟩ ↦ ?_⟩
    subst heq
    exact ⟨φ • e, (isInvariantSet_iff_forall_mem.mp hY'_inv) φ e heY', rfl⟩
  have hY_trans : IsEdgeTransversal K Γ Y := by
    rw [isEdgeTransversal_iff]
    refine ⟨hY_sub, fun S hS ↦ ?_⟩
    have h1 := (isMultipleRepSystem_iff.mp hY'_rep) (Subtype.val ⁻¹' S.edgeSet) ⟨S, hS, rfl⟩
    rw [Nat.succ_le_iff, Set.ncard_pos ((hℱ_fin _ ⟨S, hS, rfl⟩).subset Set.inter_subset_right)]
      at h1
    obtain ⟨⟨e, heΓ⟩, heY', heS⟩ := h1
    exact ⟨e, ⟨⟨e, heΓ⟩, heY', rfl⟩, heS⟩
  have hmax_le : maxCard ℱ ≤ K.edgeSet.ncard :=
    maxCard_le_of_forall fun A hA ↦ (hℱ_card A hA).2.le
  refine ⟨Y, hY_fin, hY_aut, hY_trans, ?_⟩
  rw [hY_card, ← hX'_card]
  exact hY'_card.trans (Nat.mul_le_mul_left X'.ncard hmax_le)

/-- `ℕ∞` bound matching Corollary KL `(e)`: `repESym K Γ ≤ |E(K)| * repE K Γ` whenever `K ≠ ⊥`
(the hypothesis `K ≠ ⊥` guards `0 * ⊤ = 0` in `ℕ∞` when `K = ⊥` embeds in `Γ`). -/
theorem repESym_le_edgeCount_mul_repE {K : SimpleGraph W} [Finite W] (hK : K ≠ ⊥)
    (Γ : SimpleGraph V) :
    repESym K Γ ≤ (K.edgeSet.ncard : ℕ∞) * repE K Γ := by
  by_cases htop : repE K Γ = ⊤
  · have hpos : K.edgeSet.ncard ≠ 0 := by
      intro h0
      apply hK
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hpos' : 0 < K.edgeSet.ncard :=
        (Set.ncard_pos (Set.toFinite K.edgeSet)).mpr ⟨s(u, v), huv⟩
      omega
    rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr hpos)]
    exact le_top
  · obtain ⟨X, hX_trans, hX_fin⟩ := repE_ne_top_iff_exists_finite.mp htop
    obtain ⟨X₀, hX₀_trans, hX₀_eq⟩ := exists_isEdgeTransversal_encard_eq_repE ⟨X, hX_trans⟩
    have hX₀_fin : X₀.Finite := Set.encard_ne_top_iff.mp (hX₀_eq ▸ htop)
    obtain ⟨Y, hY_fin, hY_aut, hY_trans, hY_card⟩ := theoremKL_edgeTransversal hX₀_fin hX₀_trans
    have hle : repESym K Γ ≤ Y.encard :=
      (isSymEdgeTransversal_iff.mpr ⟨hY_trans, hY_aut⟩).repESym_le
    have hcoe : (X₀.ncard : ℕ∞) = X₀.encard := hX₀_fin.cast_ncard_eq
    calc repESym K Γ ≤ Y.encard := hle
      _ = (Y.ncard : ℕ∞) := (hY_fin.cast_ncard_eq).symm
      _ ≤ ((X₀.ncard * K.edgeSet.ncard : ℕ) : ℕ∞) := Nat.cast_le.mpr hY_card
      _ = (K.edgeSet.ncard : ℕ∞) * (X₀.ncard : ℕ∞) := by rw [Nat.cast_mul, mul_comm]
      _ = (K.edgeSet.ncard : ℕ∞) * repE K Γ := by rw [hcoe, hX₀_eq]

end CorollaryKL

/-! ### 2. 100-Cycle Examples and Sharpness -/

section HundredCycles

variable {V : Type*}

/-- **100-cycle `k = 1` example (`DOR-PR-E.TEX` lines 68–80)**:
if a graph `Γ` has a finite set of vertices `X` meeting every `100`-cycle in at least one vertex,
then `Γ` admits an `(Aut Γ)`-invariant finite set `Y` meeting every `100`-cycle with
`Y.ncard ≤ 100 * X.ncard`. -/
theorem hundredCycle_one_multiple (Γ : SimpleGraph V) {X : Set V} (hX_fin : X.Finite)
    (hX_trans : IsVertexTransversal (cycleGraph 100) Γ X) :
    ∃ Y : Set V, Y.Finite ∧ IsAutInvariantVertices Γ Y ∧
      IsVertexTransversal (cycleGraph 100) Γ Y ∧ Y.ncard ≤ 100 * X.ncard := by
  obtain ⟨Y, hY_fin, hY_aut, hY_trans, hY_card⟩ := theoremKL_vertexTransversal hX_fin hX_trans
  rw [Nat.card_fin, mul_comm] at hY_card
  exact ⟨Y, hY_fin, hY_aut, hY_trans, hY_card⟩

private def disjointHundredCycles (n : ℕ) : SimpleGraph (Fin n × Fin 100) where
  Adj p q := p.1 = q.1 ∧ (cycleGraph 100).Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (cycleGraph 100).symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h ↦ (cycleGraph 100).loopless.irrefl _ h.2⟩

private lemma disjointHundredCycles_reachable_fst {n : ℕ} {p q : Fin n × Fin 100}
    (h : (disjointHundredCycles n).Reachable p q) : p.1 = q.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih => exact huv.1.trans ih

private def disjointHundredCycles_componentSubgraph {n : ℕ} (i : Fin n) :
    (disjointHundredCycles n).Subgraph where
  verts := Set.range (fun j : Fin 100 ↦ (i, j))
  Adj p q :=
    p ∈ Set.range (fun j : Fin 100 ↦ (i, j)) ∧
    q ∈ Set.range (fun j : Fin 100 ↦ (i, j)) ∧
    (disjointHundredCycles n).Adj p q
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, (disjointHundredCycles n).symm.symm _ _ h.2.2⟩⟩

private def disjointHundredCycles_componentIso {n : ℕ} (i : Fin n) :
    (disjointHundredCycles_componentSubgraph i).coe ≃g cycleGraph 100 where
  toEquiv :=
    { toFun := fun ⟨p, _⟩ ↦ p.2
      invFun := fun j ↦ ⟨(i, j), ⟨j, rfl⟩⟩
      left_inv := by
        rintro ⟨p, ⟨j, rfl⟩⟩
        rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_, ⟨j₁, rfl⟩⟩ ⟨_, ⟨j₂, rfl⟩⟩
    refine ⟨fun h ↦ ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩, rfl, h⟩, fun h ↦ h.2.2.2⟩

private def disjointHundredCycles_shiftAut {n : ℕ} (di : Fin (n + 1)) (dj : Fin 100) :
    disjointHundredCycles (n + 1) ≃g disjointHundredCycles (n + 1) where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + di, p.2 + dj)
      invFun := fun p ↦ (p.1 - di, p.2 - dj)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 di) (add_sub_cancel_right p.2 dj)
      right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 di) (sub_add_cancel p.2 dj) }
  map_rel_iff' := by
    intro p q
    change
      (p.1 + di = q.1 + di ∧ (cycleGraph 100).Adj (p.2 + dj) (q.2 + dj)) ↔
      (p.1 = q.1 ∧ (cycleGraph 100).Adj p.2 q.2)
    simp only [add_left_inj, cycleGraph_adj, add_sub_add_right_eq_sub]

/-- **Sharpness of the `100`-cycle `k = 1` bound (`DOR-PR-E.TEX` line 80)**:
for every `n : ℕ`, there exist a graph `Γ` on a finite vertex type `V` and an `n`-element vertex
transversal `X` of `100`-cycles in `Γ` such that every finite `(Aut Γ)`-invariant vertex
transversal `Y` of `100`-cycles in `Γ` satisfies `100 * n ≤ Y.ncard`. -/
theorem hundredCycle_one_multiple_sharp (n : ℕ) :
    ∃ (V : Type) (Γ : SimpleGraph V) (X : Set V),
      X.Finite ∧ X.ncard = n ∧ IsVertexTransversal (cycleGraph 100) Γ X ∧
      ∀ Y : Set V, Y.Finite → IsAutInvariantVertices Γ Y →
        IsVertexTransversal (cycleGraph 100) Γ Y → 100 * n ≤ Y.ncard := by
  let Γ := disjointHundredCycles n
  let X : Set (Fin n × Fin 100) := Set.range fun i : Fin n ↦ (i, (0 : Fin 100))
  have hinjX : Function.Injective (fun i : Fin n ↦ (i, (0 : Fin 100))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  refine ⟨Fin n × Fin 100, Γ, X, Set.toFinite X, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinjX, Nat.card_fin]
  · rw [isVertexTransversal_iff]
    intro S ⟨e⟩
    let v₀ : S.verts := e.symm (0 : Fin 100)
    let i : Fin n := v₀.1.1
    have hsub : S.verts ⊆ Set.range (fun j : Fin 100 ↦ (i, j)) := by
      intro p hp
      have hreachC : (cycleGraph 100).Reachable (0 : Fin 100) (e ⟨p, hp⟩) :=
        preconnected_cycleGraph _ _
      have hreachS : S.coe.Reachable v₀ ⟨p, hp⟩ := by
        simpa [v₀] using hreachC.map e.symm.toRelEmbedding.toRelHom
      have hreachΓ : (disjointHundredCycles n).Reachable v₀.1 p := hreachS.map S.hom
      have hfst : v₀.1.1 = p.1 := disjointHundredCycles_reachable_fst hreachΓ
      exact ⟨p.2, Prod.ext hfst rfl⟩
    have hinjC : Function.Injective (fun j : Fin 100 ↦ (i, j)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hcardC : (Set.range (fun j : Fin 100 ↦ (i, j))).ncard = 100 := by
      rw [Set.ncard_range_of_injective hinjC, Nat.card_fin]
    have hcardS : S.verts.ncard = 100 := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
    have heq : S.verts = Set.range (fun j : Fin 100 ↦ (i, j)) :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    refine ⟨(i, (0 : Fin 100)), ⟨i, rfl⟩, ?_⟩
    rw [heq]
    exact ⟨(0 : Fin 100), rfl⟩
  · intro Y _ hY_aut hY_trans
    cases n with
    | zero => simp
    | succ n' =>
      let i₀ : Fin (n' + 1) := 0
      obtain ⟨y₀, hy₀Y, _⟩ :=
        (isVertexTransversal_iff.mp hY_trans) (disjointHundredCycles_componentSubgraph i₀)
          ⟨disjointHundredCycles_componentIso i₀⟩
      have hY_univ : Y = Set.univ := by
        ext p
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        let φ := disjointHundredCycles_shiftAut (p.1 - y₀.1) (p.2 - y₀.2)
        have hφy₀ : φ y₀ = p :=
          Prod.ext (add_sub_cancel y₀.1 p.1) (add_sub_cancel y₀.2 p.2)
        exact hφy₀ ▸ hY_aut.apply_mem φ hy₀Y
      rw [hY_univ, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

/-- **100-cycle `k = 2` symmetrization and repaired sharp `2`-multiple bound
(`DOR-PR-E.TEX` lines 143–146)**:
if a graph `Γ` possesses a finite vertex set `X` meeting every `100`-cycle in at least `2`
vertices, then:
1. `Γ` admits an `(Aut Γ)`-invariant finite vertex transversal `Y` of `100`-cycles with
   `Y.ncard ≤ 50 * X.ncard` (from `symmetrizeMultiRep_spec` at `k = 2, m = 100`);
2. `Γ` admits an `(Aut Γ)`-invariant finite vertex set `Y` meeting every `100`-cycle in at least
   `2` vertices with `Y.ncard ≤ 99 * X.ncard` (from `exists_k_multiple_invariant_rep` at
   `k = 2, m = 100`). -/
theorem hundredCycle_two_multiple_repaired (Γ : SimpleGraph V) {X : Set V} (hX_fin : X.Finite)
    (hX_two : ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) → 2 ≤ (X ∩ S.verts).ncard) :
    (∃ Y : Set V, Y.Finite ∧ IsAutInvariantVertices Γ Y ∧
      IsVertexTransversal (cycleGraph 100) Γ Y ∧ Y.ncard ≤ 50 * X.ncard) ∧
    (∃ Y : Set V, Y.Finite ∧ IsAutInvariantVertices Γ Y ∧
      (∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) → 2 ≤ (Y ∩ S.verts).ncard) ∧
      Y.ncard ≤ 99 * X.ncard) := by
  let _ : MulAction (Γ ≃g Γ) V := autVertexAction Γ
  let ℱ : Set (Set V) :=
    {A : Set V | ∃ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) ∧ S.verts = A}
  have hℱ_inv : IsFamilyInvariant (Γ ≃g Γ) ℱ := subgraph_verts_family_invariant Γ
  have hℱ_100 : ∀ A ∈ ℱ, A.Finite ∧ A.ncard ≤ 100 := by
    intro A hA
    obtain ⟨hfin, hcard⟩ := subgraph_verts_finite_ncard hA
    rw [Nat.card_fin] at hcard
    exact ⟨hfin, hcard.le⟩
  have hX_rep : IsMultipleRepSystem 2 ℱ X := by
    rw [isMultipleRepSystem_iff]
    rintro _ ⟨S, hS, rfl⟩
    exact hX_two S hS
  refine ⟨?_, ?_⟩
  · obtain ⟨hY_fin, hY_inv, hY_rep, _, hY_card⟩ :=
      symmetrizeMultiRep_spec hℱ_inv (k := 2) (m := 100) (by decide) hℱ_100 hX_fin hX_rep
    have hY_aut : IsAutInvariantVertices Γ (symmetrizeMultiRep (Γ ≃g Γ) 2 100 X) := by
      rw [isAutInvariantVertices_iff_mem_iff]
      intro φ v
      exact (isInvariantSet_iff_mem_iff.mp hY_inv) φ v
    have hY_trans : IsVertexTransversal (cycleGraph 100) Γ
        (symmetrizeMultiRep (Γ ≃g Γ) 2 100 X) := by
      rw [isVertexTransversal_iff]
      intro S hS
      have h1 := (isMultipleRepSystem_iff.mp hY_rep) S.verts ⟨S, hS, rfl⟩
      rwa [Nat.succ_le_iff,
        Set.ncard_pos ((hℱ_100 _ ⟨S, hS, rfl⟩).1.subset Set.inter_subset_right)] at h1
    refine ⟨symmetrizeMultiRep (Γ ≃g Γ) 2 100 X, hY_fin, hY_aut, hY_trans, ?_⟩
    omega
  · obtain ⟨Y, hY_fin, hY_inv, hY_rep, hY_card⟩ :=
      exists_k_multiple_invariant_rep hℱ_inv (k := 2) (m := 100) hℱ_100 hX_fin hX_rep
    have hY_aut : IsAutInvariantVertices Γ Y := by
      rw [isAutInvariantVertices_iff_mem_iff]
      intro φ v
      exact (isInvariantSet_iff_mem_iff.mp hY_inv) φ v
    have hY_two : ∀ S : Γ.Subgraph, Nonempty (S.coe ≃g cycleGraph 100) →
        2 ≤ (Y ∩ S.verts).ncard := fun S hS ↦
      (isMultipleRepSystem_iff.mp hY_rep) S.verts ⟨S, hS, rfl⟩
    refine ⟨Y, hY_fin, hY_aut, hY_two, ?_⟩
    rw [mul_comm] at hY_card
    exact hY_card

end HundredCycles

end Papers.arxiv_2306_11883
