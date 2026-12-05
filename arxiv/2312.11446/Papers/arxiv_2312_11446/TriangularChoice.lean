module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Triangular Choice Multigraphs, Edge Multiplicities, and Weights

This module formalizes triangular choice multigraphs (TCMs), their canonical multigraph realization
in `Graph V (Finset V)`, edge multiplicities, single-triple swaps, the exponential weight function
`w(G, α)`, and the extremal function `H(m, α)` under standard Lean axioms.

## Main declarations

- `TriangularChoiceMultigraph` (`TCM`): assigns a non-diagonal pair in each vertex triple.
- `TCM.comap`, `TCM.restrict`, `TCM.replaceChoice`: pullbacks, restrictions, and single-triple
  choice replacements.
- `TCM.toGraph`: canonical multigraph realization in `Graph V (Finset V)`.
- `TCM.sym2Mult`, `TCM.edgeMult`, `TCM.sum_sym2Mult_eq_choose_three`: edge multiplicities and
  total-multiplicity identity.
- `TCM.tcmWeight`, `maxTCMWeight`, `TCM.IsExtremal`: exponential edge-multiplicity weight `w(G, α)`
  and extremal weight `H(m, α)` for arbitrary real base `α`.
- `TCM.tcmWeight_replaceChoice_sub`: exact change in weight after swapping one triple's edge.

## Source correspondence

- Definition 1.3 (first part, `mainr_3.tex`): `TriangularChoiceMultigraph`, `TCM.toGraph`,
  `TCM.edgeMult`.
- Question 1.4 (`mainr_3.tex`): `TCM.tcmWeight`, `maxTCMWeight`, `TCM.IsExtremal`.
-/

public section

open Set Finset
open scoped Graph

namespace Papers.arxiv_2312_11446

/-! ### Triangular choice multigraphs and basic operations -/

/-- A triangular choice multigraph on a vertex type `V` assigns to every 3-element subset
`T ⊆ V` one non-diagonal unordered pair of vertices contained in `T`. -/
structure TriangularChoiceMultigraph (V : Type*) where
  /-- Edge chosen from each vertex triple `T`. -/
  choice : (T : Finset V) → T.card = 3 → Sym2 V
  /-- Both endpoints of the chosen edge lie in `T`. -/
  choice_mem : ∀ T (hT : T.card = 3), ∀ v ∈ choice T hT, v ∈ T
  /-- The chosen edge is never a self-loop. -/
  not_isDiag : ∀ T (hT : T.card = 3), ¬ (choice T hT).IsDiag

/-- Shorthand for `TriangularChoiceMultigraph`. -/
abbrev TCM := TriangularChoiceMultigraph

namespace TCM

section Basic

variable {V W U : Type*}

@[ext]
theorem ext {G₁ G₂ : TCM V} (h : ∀ T hT, G₁.choice T hT = G₂.choice T hT) : G₁ = G₂ := by
  cases G₁; cases G₂; congr; funext T hT; exact h T hT

private lemma exists_pair_mem_of_card_three {T : Finset V} (hT : T.card = 3) :
    ∃ u v : V, u ∈ T ∧ v ∈ T ∧ u ≠ v := by
  classical
  obtain ⟨u, v, _, huv, _, _, hEq⟩ := Finset.card_eq_three.mp hT
  exact ⟨u, v, by simp [hEq], by simp [hEq], huv⟩

private noncomputable def defaultTCM (V : Type*) : TCM V where
  choice T hT :=
    let p := exists_pair_mem_of_card_three hT; s(p.choose, p.choose_spec.choose)
  choice_mem T hT v hv := by
    classical
    let p := exists_pair_mem_of_card_three hT
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
      [exact p.choose_spec.choose_spec.1; exact p.choose_spec.choose_spec.2.1]
  not_isDiag T hT := by
    let p := exists_pair_mem_of_card_three hT
    simpa [Sym2.mk_isDiag_iff] using p.choose_spec.choose_spec.2.2

noncomputable instance instNonempty (V : Type*) : Nonempty (TCM V) := ⟨defaultTCM V⟩

instance instFinite [Finite V] : Finite (TCM V) := by
  refine Finite.of_injective (fun G (T : {T : Finset V // T.card = 3}) ↦ G.choice T.1 T.2) ?_
  intro G₁ G₂ h; exact ext fun T hT ↦ congr_fun h ⟨T, hT⟩

noncomputable instance instFintype [Fintype V] : Fintype (TCM V) := Fintype.ofFinite (TCM V)

private lemma sym2_map_inv_eq {V W : Type*} (f : W ↪ V) (T : Finset W) (w₀ : W)
    (e : Sym2 V) (he : ∀ v ∈ e, ∃ u ∈ T, f u = v) :
    let g : V → W := fun v ↦ by classical exact if hv : ∃ w, f w = v then hv.choose else w₀
    (e.map g).map f = e := by
  classical
  intro g; rw [Sym2.map_map]
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨ua, _, hua⟩ := he a (Sym2.mem_mk_left a b)
    obtain ⟨ub, _, hub⟩ := he b (Sym2.mem_mk_right a b)
    have hfg (u : W) : f (g (f u)) = f u := by
      dsimp [g]; split_ifs with h <;> [exact h.choose_spec; exact absurd ⟨u, rfl⟩ h]
    simp only [Sym2.map_mk, Function.comp_apply, ← hua, ← hub, hfg ua, hfg ub]

/-- Pull back a TCM along an injective vertex map `f : W ↪ V`. -/
noncomputable def comap (f : W ↪ V) (G : TCM V) : TCM W where
  choice T hT := by
    classical
    have hmem : ∀ v ∈ G.choice (T.map f) ((Finset.card_map f).trans hT), ∃ w ∈ T, f w = v :=
      fun v hv ↦ Finset.mem_map.mp (G.choice_mem _ _ v hv)
    exact (G.choice (T.map f) ((Finset.card_map f).trans hT)).map
      fun v ↦ if hv : ∃ w, f w = v then hv.choose else (hmem _ (Sym2.out_fst_mem _)).choose
  choice_mem T hT w hw := by
    classical
    set e := G.choice (T.map f) ((Finset.card_map f).trans hT)
    have hmem : ∀ v ∈ e, ∃ u ∈ T, f u = v :=
      fun v hv ↦ Finset.mem_map.mp (G.choice_mem _ _ v hv)
    have hmap := sym2_map_inv_eq f T (hmem _ (Sym2.out_fst_mem _)).choose e hmem
    have hw' : f w ∈ e := hmap ▸ Sym2.mem_map.mpr ⟨w, hw, rfl⟩
    simpa [Finset.mem_map, f.injective.eq_iff] using G.choice_mem _ _ (f w) hw'
  not_isDiag T hT := by
    classical
    set e := G.choice (T.map f) ((Finset.card_map f).trans hT)
    have hmem : ∀ v ∈ e, ∃ u ∈ T, f u = v :=
      fun v hv ↦ Finset.mem_map.mp (G.choice_mem _ _ v hv)
    have hmap := sym2_map_inv_eq f T (hmem _ (Sym2.out_fst_mem _)).choose e hmem
    exact fun hdiag ↦ G.not_isDiag _ _ (hmap ▸ Sym2.IsDiag.map hdiag)

@[simp]
theorem map_comap_choice (f : W ↪ V) (G : TCM V) (T : Finset W) (hT : T.card = 3) :
    ((G.comap f).choice T hT).map f =
      G.choice (T.map f) ((Finset.card_map f).trans hT) := by
  classical
  set e := G.choice (T.map f) ((Finset.card_map f).trans hT)
  have hmem : ∀ v ∈ e, ∃ u ∈ T, f u = v :=
    fun v hv ↦ Finset.mem_map.mp (G.choice_mem _ _ v hv)
  exact sym2_map_inv_eq f T (hmem _ (Sym2.out_fst_mem _)).choose e hmem

@[simp]
theorem comap_choice_eq_iff (f : W ↪ V) (G : TCM V) (T : Finset W) (hT : T.card = 3)
    (x y : W) :
    (G.comap f).choice T hT = s(x, y) ↔
      G.choice (T.map f) ((Finset.card_map f).trans hT) = s(f x, f y) := by
  rw [← map_comap_choice f G T hT, ← Sym2.map_mk f x y]
  exact (Sym2.map.injective f.injective).eq_iff.symm

@[simp]
theorem comap_id (G : TCM V) : G.comap (Function.Embedding.refl V) = G :=
  ext fun T hT ↦ by simpa using map_comap_choice (Function.Embedding.refl V) G T hT

theorem comap_comp (f : U ↪ W) (g : W ↪ V) (G : TCM V) :
    G.comap (f.trans g) = (G.comap g).comap f := by
  refine ext fun T hT ↦ ?_; apply Sym2.map.injective (f.trans g).injective
  rw [map_comap_choice]
  have h1 := map_comap_choice f (G.comap g) T hT
  have h2 := map_comap_choice g G (T.map f) ((Finset.card_map f).trans hT)
  have hmap : Sym2.map (f.trans g) (((G.comap g).comap f).choice T hT) =
      Sym2.map g (Sym2.map f (((G.comap g).comap f).choice T hT)) := by
    rw [Sym2.map_map]; rfl
  rw [hmap, h1, h2]; simp [Finset.map_map]

/-- Restrict a TCM to a subset `S ⊆ V` of vertices. -/
noncomputable abbrev restrict (S : Set V) (G : TCM V) : TCM S :=
  G.comap (Function.Embedding.subtype (· ∈ S))

theorem restrict_def (S : Set V) (G : TCM V) :
    G.restrict S = G.comap (Function.Embedding.subtype (· ∈ S)) := rfl

theorem restrict_choice_eq_iff (S : Set V) (G : TCM V) (T : Finset S) (hT : T.card = 3)
    (x y : S) :
    (G.restrict S).choice T hT = s(x, y) ↔
      G.choice (T.map (Function.Embedding.subtype (· ∈ S)))
        ((Finset.card_map _).trans hT) = s(x.1, y.1) :=
  comap_choice_eq_iff (Function.Embedding.subtype (· ∈ S)) G T hT x y

/-- Replace the edge choice on a single vertex triple `T₀` with `e`. -/
@[expose] def replaceChoice [DecidableEq V] (G : TCM V) (T₀ : Finset V) (e : Sym2 V)
    (hmem : ∀ v ∈ e, v ∈ T₀) (hdiag : ¬ e.IsDiag) : TCM V where
  choice T hT := if T = T₀ then e else G.choice T hT
  choice_mem T hT v hv := by
    split_ifs at hv with h; exacts [h ▸ hmem v hv, G.choice_mem T hT v hv]
  not_isDiag T hT := by split_ifs with h; exacts [hdiag, G.not_isDiag T hT]

theorem replaceChoice_choice_of_eq [DecidableEq V] (G : TCM V) {T₀ T : Finset V}
    (hT : T.card = 3) (e : Sym2 V) (hmem : ∀ v ∈ e, v ∈ T₀) (hdiag : ¬ e.IsDiag)
    (h : T = T₀) : (G.replaceChoice T₀ e hmem hdiag).choice T hT = e := by simp [replaceChoice, h]

theorem replaceChoice_choice_of_ne [DecidableEq V] (G : TCM V) {T₀ T : Finset V}
    (hT : T.card = 3) (e : Sym2 V) (hmem : ∀ v ∈ e, v ∈ T₀) (hdiag : ¬ e.IsDiag)
    (h : T ≠ T₀) : (G.replaceChoice T₀ e hmem hdiag).choice T hT = G.choice T hT := by
  simp [replaceChoice, h]

theorem replaceChoice_self [DecidableEq V] (G : TCM V) {T₀ : Finset V} (hT₀ : T₀.card = 3) :
    G.replaceChoice T₀ (G.choice T₀ hT₀) (G.choice_mem T₀ hT₀) (G.not_isDiag T₀ hT₀) = G := by
  refine ext fun T hT ↦ ?_; by_cases h : T = T₀ <;> simp [replaceChoice, h]

/-! ### Canonical `Graph V (Finset V)` realization and edge multiplicities -/

/-- Canonical multigraph realization of a TCM `G` in `Graph V (Finset V)`. -/
@[expose] def toGraph (G : TCM V) : Graph V (Finset V) where
  vertexSet := Set.univ
  edgeSet := {T : Finset V | T.card = 3}
  IsLink T x y := ∃ hT : T.card = 3, G.choice T hT = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨hT, h⟩ ↦ ⟨hT, h.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    obtain ⟨_, h₁⟩ := h₁; obtain ⟨_, h₂⟩ := h₂
    rcases Sym2.eq_iff.mp (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink T := by
    refine ⟨fun hT ↦ ?_, fun ⟨_, _, hT, _⟩ ↦ hT⟩
    change T.card = 3 at hT; generalize he : G.choice T hT = e
    obtain ⟨x, y⟩ := e; exact ⟨x, y, hT, he⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem toGraph_vertexSet (G : TCM V) : V(G.toGraph) = Set.univ := rfl
@[simp] theorem toGraph_edgeSet (G : TCM V) : E(G.toGraph) = {T : Finset V | T.card = 3} := rfl
@[simp] theorem toGraph_isLink (G : TCM V) (T : Finset V) (x y : V) :
    G.toGraph.IsLink T x y ↔ ∃ hT : T.card = 3, G.choice T hT = s(x, y) := Iff.rfl

instance toGraph_loopless (G : TCM V) : (G.toGraph).Loopless where
  not_isLoopAt T x h := by obtain ⟨hT, hch⟩ := h; exact G.not_isDiag T hT (hch ▸ rfl)

theorem total_edge_count [Fintype V] (G : TCM V) :
    (E(G.toGraph)).ncard = (Fintype.card V).choose 3 := by
  classical
  have hset : E(G.toGraph) = ((Finset.univ : Finset V).powersetCard 3 : Set (Finset V)) := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]

/-- Multiplicity of an unordered pair `e : Sym2 V` in `G`. -/
@[expose] noncomputable def sym2Mult (G : TCM V) (e : Sym2 V) : ℕ :=
  {T : Finset V | ∃ hT : T.card = 3, G.choice T hT = e}.ncard

/-- Multiplicity of the edge between `x` and `y` in `G`. -/
@[expose] noncomputable def edgeMult (G : TCM V) (x y : V) : ℕ := G.sym2Mult s(x, y)

theorem sym2Mult_def (G : TCM V) (e : Sym2 V) :
    G.sym2Mult e = {T : Finset V | ∃ hT : T.card = 3, G.choice T hT = e}.ncard := rfl

theorem edgeMult_def (G : TCM V) (x y : V) : G.edgeMult x y = G.sym2Mult s(x, y) := rfl

theorem edgeMult_comm (G : TCM V) (x y : V) : G.edgeMult x y = G.edgeMult y x := by
  simp [edgeMult, Sym2.eq_swap]

theorem sym2Mult_eq_zero_of_isDiag (G : TCM V) {e : Sym2 V} (he : e.IsDiag) :
    G.sym2Mult e = 0 := by
  have hempty : {T : Finset V | ∃ hT : T.card = 3, G.choice T hT = e} = ∅ := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun hT hch ↦ G.not_isDiag T hT (hch ▸ he)
  rw [sym2Mult_def, hempty, Set.ncard_empty]

@[simp]
theorem edgeMult_self (G : TCM V) (x : V) : G.edgeMult x x = 0 :=
  G.sym2Mult_eq_zero_of_isDiag (Sym2.diag_isDiag x)

theorem edgeMult_eq_ncard (G : TCM V) (x y : V) :
    G.edgeMult x y = {T : Finset V | G.toGraph.IsLink T x y}.ncard := rfl

theorem sym2Mult_eq_card_filter [Fintype V] [DecidableEq V] (G : TCM V) (e : Sym2 V) :
    G.sym2Mult e = ((Finset.univ : Finset V).powersetCard 3 |>.filter
      fun T ↦ if hT : T.card = 3 then G.choice T hT = e else False).card := by
  rw [sym2Mult_def, ← Set.ncard_coe_finset]; congr 1; ext T
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hT, hc⟩ ↦ ⟨hT, by simp [hT, hc]⟩,
    fun ⟨hT, h⟩ ↦ ⟨hT, by simp only [hT, ↓reduceDIte] at h; exact h⟩⟩

theorem edgeMult_eq_card_filter [Fintype V] [DecidableEq V] (G : TCM V) (x y : V) :
    G.edgeMult x y = ((Finset.univ : Finset V).powersetCard 3 |>.filter
      fun T ↦ if hT : T.card = 3 then G.choice T hT = s(x, y) else False).card :=
  G.sym2Mult_eq_card_filter s(x, y)

private lemma card_triple_insert [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

lemma eq_triple_of_mem [DecidableEq V] {T : Finset V} (hT : T.card = 3)
    {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : T = {x, y, z} := by
  have hsub : {x, y, z} ⊆ T := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have h3 := card_triple_insert hxy hxz.symm hyz.symm
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem edgeMult_eq_card_third [Fintype V] [DecidableEq V] (G : TCM V) {x y : V}
    (hxy : x ≠ y) :
    G.edgeMult x y = ((Finset.univ \ {x, y}).filter fun z ↦
      if h : ({x, y, z} : Finset V).card = 3 then
        G.choice {x, y, z} h = s(x, y) else False).card := by
  rw [edgeMult_eq_card_filter]; symm
  refine Finset.card_bij (fun z _ ↦ ({x, y, z} : Finset V)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hz
    have hT := card_triple_insert hxy hz.1.1 hz.1.2
    have hch := hz.2; simp only [hT, ↓reduceDIte] at hch
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, hT,
      ↓reduceDIte, hch, and_self]
  · intro z₁ hz₁ z₂ hz₂ hEq
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and] at hz₁ hz₂
    have hz₁mem : z₁ ∈ ({x, y, z₂} : Finset V) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₁))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁mem
    rcases hz₁mem with rfl | rfl | rfl
    · exact absurd rfl hz₁.1.1
    · exact absurd rfl hz₁.1.2
    · rfl
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    rcases hT with ⟨hc, hch⟩; simp only [hc, ↓reduceDIte] at hch
    have hxT := G.choice_mem T hc x (hch ▸ Sym2.mem_mk_left x y)
    have hyT := G.choice_mem T hc y (hch ▸ Sym2.mem_mk_right x y)
    have hsub : {x, y} ⊆ T := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv' <;>
        [exact hxT; rwa [Finset.mem_singleton.mp hv']]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_sdiff_of_subset hsub, hc, Finset.card_pair hxy])
    have hzm : z ∈ T \ {x, y} := hz ▸ Finset.mem_singleton_self z
    have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp hzm).2 (by simp [h])
    have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp hzm).2 (by simp [h])
    have hTeq := (eq_triple_of_mem hc hxT hyT (Finset.mem_sdiff.mp hzm).1
      hxy hzx.symm hzy.symm).symm
    have h3 := card_triple_insert hxy hzx hzy
    refine ⟨z, ?_, hTeq⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and, hzx, hzy, not_false_eq_true, and_self, h3,
      ↓reduceDIte]
    exact (by subst hTeq; exact hch : G.choice {x, y, z} h3 = s(x, y))

theorem edgeMult_le_card_sub_two [Fintype V] (G : TCM V) {x y : V} (hxy : x ≠ y) :
    G.edgeMult x y ≤ Fintype.card V - 2 := by
  classical
  rw [G.edgeMult_eq_card_third hxy]
  calc _ ≤ (Finset.univ \ {x, y} : Finset V).card := Finset.card_filter_le _ _
    _ = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hxy]

theorem sum_sym2Mult_eq_choose_three [Fintype V] [DecidableEq V] (G : TCM V) :
    ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag), G.sym2Mult e =
      (Fintype.card V).choose 3 := by
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    let f : Finset V → Sym2 V := fun T ↦ if hT : T.card = 3 then G.choice T hT else Sym2.diag v₀
    have hf : ∀ T ∈ (Finset.univ : Finset V).powersetCard 3,
        f T ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag) := fun T hT ↦ by
      have hc := (Finset.mem_powersetCard.mp hT).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hc, ↓reduceDIte]
      exact G.not_isDiag T hc
    have hsum := Finset.card_eq_sum_card_fiberwise hf
    rw [Finset.card_powersetCard, Finset.card_univ] at hsum; rw [hsum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [G.sym2Mult_eq_card_filter e]; congr 1; ext T
    simp only [f, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    by_cases hc : T.card = 3 <;> simp [hc]

theorem sum_edgeMult_lt_eq_choose_three {m : ℕ} (G : TCM (Fin m)) :
    ∑ x : Fin m, ∑ y : Fin m, (if x < y then G.edgeMult x y else 0) = m.choose 3 := by
  have hsum := G.sum_sym2Mult_eq_choose_three; rw [Fintype.card_fin] at hsum; rw [← hsum]
  let P := ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2
  have h1 : (∑ x : Fin m, ∑ y : Fin m, if x < y then G.edgeMult x y else 0) =
      ∑ p ∈ P, G.edgeMult p.1 p.2 := by
    rw [← Finset.sum_product']; simp [P, Finset.sum_filter]
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ by simp [Finset.mem_filter, Sym2.mk_isDiag_iff, (Finset.mem_filter.mp hp).2.ne])
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp hEq with ⟨h11, h22⟩ | ⟨_, _⟩ <;> [exact Prod.ext h11 h22; omega])
    (fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        rcases lt_or_gt_of_ne (Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2) with h | h
        · exact ⟨(a, b), by simp [P, h], rfl⟩
        · exact ⟨(b, a), by simp [P, h], Sym2.eq_swap⟩)
    (fun _ _ ↦ rfl)

theorem sym2Mult_comap_equiv (e : W ≃ V) (G : TCM V) (p : Sym2 W) :
    (G.comap e.toEmbedding).sym2Mult p = G.sym2Mult (p.map e) := by
  classical
  have hs : Set.InjOn (Finset.map e.toEmbedding)
      {T : Finset W | ∃ hT : T.card = 3, (G.comap e.toEmbedding).choice T hT = p} :=
    fun _ _ _ _ h ↦ Finset.map_inj.mp h
  rw [sym2Mult_def, sym2Mult_def, ← hs.ncard_image]
  congr 1; ext T'; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, ⟨hT, hch⟩, rfl⟩
    refine ⟨(Finset.card_map e.toEmbedding).trans hT, ?_⟩
    simpa [hch] using (G.map_comap_choice e.toEmbedding T hT).symm
  · rintro ⟨hT', hch'⟩
    let T : Finset W := T'.map e.symm.toEmbedding
    have hm : T.map e.toEmbedding = T' := by simp [T, Finset.map_map]
    have hT : T.card = 3 := by rw [← Finset.card_map e.toEmbedding, hm]; exact hT'
    refine ⟨T, ⟨hT, ?_⟩, hm⟩
    apply Sym2.map.injective e.injective
    have hc := G.map_comap_choice e.toEmbedding T hT
    change Sym2.map (⇑e) _ = _ at hc
    rw [hc]; simpa [hm] using hch'

theorem edgeMult_comap_equiv (e : W ≃ V) (G : TCM V) (x y : W) :
    (G.comap e.toEmbedding).edgeMult x y = G.edgeMult (e x) (e y) := by
  rw [edgeMult_def, sym2Mult_comap_equiv, Sym2.map_mk]; rfl

private lemma card_filter_eq_add_one {α : Type*} (S : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a : α)
    (haS : a ∈ S) (hp : p a) (hq : ¬ q a) (heq : ∀ x ∈ S, x ≠ a → (p x ↔ q x)) :
    (S.filter p).card = (S.filter q).card + 1 := by
  classical
  have herase : (S.filter p).erase a = S.filter q := by
    ext x; simp only [Finset.mem_erase, Finset.mem_filter]
    by_cases hx : x = a
    · subst hx; simp [hq]
    · exact ⟨fun ⟨_, hxS, hpx⟩ ↦ ⟨hxS, (heq x hxS hx).mp hpx⟩,
        fun ⟨hxS, hqx⟩ ↦ ⟨hx, hxS, (heq x hxS hx).mpr hqx⟩⟩
  rw [← herase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haS, hp⟩)]

theorem sym2Mult_replaceChoice_eq [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) :
    (G.replaceChoice T₀ e hmem hdiag).sym2Mult e = G.sym2Mult e + 1 := by
  have : Fintype V := Fintype.ofFinite V
  rw [sym2Mult_eq_card_filter, sym2Mult_eq_card_filter]
  exact card_filter_eq_add_one _ _ _ T₀ (by simp [hT₀])
    (by simp [hT₀, replaceChoice_choice_of_eq]) (by simp [hT₀, hne.symm])
    fun T _ hT ↦ by
      by_cases hc : T.card = 3 <;> simp [hc, replaceChoice_choice_of_ne _ _ _ _ _ hT]

theorem sym2Mult_replaceChoice_self [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) :
    (G.replaceChoice T₀ e hmem hdiag).sym2Mult (G.choice T₀ hT₀) + 1 =
      G.sym2Mult (G.choice T₀ hT₀) := by
  have : Fintype V := Fintype.ofFinite V
  rw [sym2Mult_eq_card_filter, sym2Mult_eq_card_filter]
  exact (card_filter_eq_add_one _ _ _ T₀ (by simp [hT₀]) (by simp [hT₀])
    (by simp [hT₀, replaceChoice_choice_of_eq, hne])
    fun T _ hT ↦ by
      by_cases hc : T.card = 3 <;> simp [hc, replaceChoice_choice_of_ne _ _ _ _ _ hT]).symm

theorem sym2Mult_replaceChoice_ne [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e f : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hf₁ : f ≠ e) (hf₀ : f ≠ G.choice T₀ hT₀) :
    (G.replaceChoice T₀ e hmem hdiag).sym2Mult f = G.sym2Mult f := by
  have : Fintype V := Fintype.ofFinite V
  rw [sym2Mult_eq_card_filter, sym2Mult_eq_card_filter]; congr 1; ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  by_cases hT : T = T₀
  · subst hT; simp [hT₀, replaceChoice_choice_of_eq, hf₁.symm, hf₀.symm]
  · by_cases hc : T.card = 3 <;> simp [hc, replaceChoice_choice_of_ne _ _ _ _ _ hT]

theorem edgeMult_replaceChoice_eq [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {x y : V} (hx : x ∈ T₀) (hy : y ∈ T₀)
    (hxy : x ≠ y) (hne : s(x, y) ≠ G.choice T₀ hT₀) :
    (G.replaceChoice T₀ s(x, y)
      (fun _ hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ hx) (· ▸ hy))
      (Sym2.mk_isDiag_iff.not.mpr hxy)).edgeMult x y = G.edgeMult x y + 1 :=
  G.sym2Mult_replaceChoice_eq hT₀ _ _ hne

theorem edgeMult_replaceChoice_self [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) {u v : V}
    (huv : G.choice T₀ hT₀ = s(u, v)) :
    (G.replaceChoice T₀ e hmem hdiag).edgeMult u v + 1 = G.edgeMult u v := by
  rw [edgeMult_def, edgeMult_def, ← huv]
  exact G.sym2Mult_replaceChoice_self hT₀ hmem hdiag hne

theorem edgeMult_replaceChoice_ne [Finite V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) {u v : V} (hf₁ : s(u, v) ≠ e) (hf₀ : s(u, v) ≠ G.choice T₀ hT₀) :
    (G.replaceChoice T₀ e hmem hdiag).edgeMult u v = G.edgeMult u v :=
  G.sym2Mult_replaceChoice_ne hT₀ hmem hdiag hf₁ hf₀

end Basic

/-! ### Exponential weights and extremal TCMs -/

section Weight

variable {V W : Type*}

/-- Exponential edge-multiplicity weight `w(G, α) = ∑_{e ∈ V^(2)} α^{m_e}` of a TCM `G`. -/
@[expose] noncomputable def tcmWeight [Fintype V] (G : TCM V) (α : ℝ) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag), α ^ (G.sym2Mult e)

theorem tcmWeight_def [Fintype V] [DecidableEq V] (G : TCM V) (α : ℝ) :
    G.tcmWeight α =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag), α ^ (G.sym2Mult e) := by
  rw [tcmWeight]; congr 1; ext e; simp

theorem tcmWeight_eq_sum_powersetCard [Fintype V] [DecidableEq V] (G : TCM V) (α : ℝ) :
    G.tcmWeight α = ∑ p ∈ (Finset.univ : Finset V).powersetCard 2,
      α ^ {T : Finset V | ∃ hT : T.card = 3, (G.choice T hT).toFinset = p}.ncard := by
  rw [tcmWeight_def]
  refine Finset.sum_bij (fun e _ ↦ e.toFinset)
    (fun e he ↦ by simp [Finset.mem_powersetCard,
      Sym2.card_toFinset_of_not_isDiag e (Finset.mem_filter.mp he).2])
    (fun e₁ he₁ e₂ he₂ hEq ↦ by
      have hnd1 := (Finset.mem_filter.mp he₁).2
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha₁ : a₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ by simp
          have hb₁ : b₁ ∈ ({a₂, b₂} : Finset V) := hEq ▸ by simp
          have hne1 : a₁ ≠ b₁ := Sym2.mk_isDiag_iff.not.mp hnd1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
          rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
            first | exact absurd rfl hne1 | rfl | exact Sym2.eq_swap)
    (fun p hp ↦ by
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      exact ⟨s(x, y), by simp [Finset.mem_filter, Sym2.mk_isDiag_iff, hxy], Sym2.toFinset_mk_eq⟩)
    (fun e _ ↦ by
      refine congrArg (α ^ ·) (congrArg Set.ncard ?_)
      ext T; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun hT ↦ ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
      have hndT := G.not_isDiag T hT
      generalize hc : G.choice T hT = c at h hndT
      induction c using Sym2.ind with | _ a b =>
        induction e using Sym2.ind with | _ c d =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
          have ha : a ∈ ({c, d} : Finset V) := h ▸ by simp
          have hb : b ∈ ({c, d} : Finset V) := h ▸ by simp
          have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp hndT
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            first | exact absurd rfl hne | rfl | exact Sym2.eq_swap)

theorem tcmWeight_eq_half_sum_ne [Fintype V] [DecidableEq V] (G : TCM V) (α : ℝ) :
    2 * G.tcmWeight α = ∑ x : V, ∑ y : V, if x ≠ y then α ^ (G.edgeMult x y) else 0 := by
  rw [tcmWeight_def]
  let P := ((Finset.univ : Finset V) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  let D := (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)
  have hP : (∑ x : V, ∑ y : V, if x ≠ y then α ^ G.edgeMult x y else 0) =
      ∑ p ∈ P, α ^ G.sym2Mult s(p.1, p.2) := by
    rw [← Finset.sum_product']; simp [P, Finset.sum_filter, edgeMult_def]
  rw [hP]
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ D := fun p hp ↦ by
    simp [D, Finset.mem_filter, Sym2.mk_isDiag_iff, (Finset.mem_filter.mp hp).2]
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
    have hfib : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩;
        exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩]
    have hsum_eq : ∑ p ∈ P.filter (fun p ↦ s(p.1, p.2) = s(a, b)), α ^ G.sym2Mult s(p.1, p.2) =
        ∑ _ ∈ ({(a, b), (b, a)} : Finset (V × V)), α ^ G.sym2Mult s(a, b) := by
      rw [hfib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rfl
      · rw [Finset.mem_singleton.mp hp', Sym2.eq_swap]
    rw [hsum_eq, Finset.sum_const, Finset.card_pair (fun h ↦ hab (congrArg Prod.fst h)),
      nsmul_eq_mul, Nat.cast_ofNat]

theorem tcmWeight_comap_equiv [Fintype V] [Fintype W] (e : W ≃ V) (G : TCM V) (α : ℝ) :
    (G.comap e.toEmbedding).tcmWeight α = G.tcmWeight α := by
  classical
  rw [tcmWeight_def, tcmWeight_def]
  refine Finset.sum_bij (fun p _ ↦ p.map e)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [Sym2.isDiag_map e.injective])
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun q hq ↦ by
      refine ⟨q.map e.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rwa [Sym2.isDiag_map e.symm.injective]
      · simp [Sym2.map_map])
    (fun p _ ↦ congrArg (α ^ ·) (sym2Mult_comap_equiv e G p))

theorem tcmWeight_replaceChoice_sub [Fintype V] [DecidableEq V] (G : TCM V)
    {T₀ : Finset V} (hT₀ : T₀.card = 3) {e : Sym2 V} (hmem : ∀ v ∈ e, v ∈ T₀)
    (hdiag : ¬ e.IsDiag) (hne : e ≠ G.choice T₀ hT₀) (α : ℝ) :
    (G.replaceChoice T₀ e hmem hdiag).tcmWeight α - G.tcmWeight α =
      α ^ (G.sym2Mult e + 1) + α ^ (G.sym2Mult (G.choice T₀ hT₀) - 1) -
        α ^ (G.sym2Mult e) - α ^ (G.sym2Mult (G.choice T₀ hT₀)) := by
  let G' := G.replaceChoice T₀ e hmem hdiag
  let e₀ := G.choice T₀ hT₀
  let D := (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)
  have heD : e ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag⟩
  have he₀D : e₀ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.not_isDiag T₀ hT₀⟩
  have he₀_pos : 1 ≤ G.sym2Mult e₀ := by
    rw [sym2Mult_eq_card_filter]; refine Finset.card_pos.mpr ⟨T₀, ?_⟩
    simp [Finset.mem_filter, Finset.mem_powersetCard, hT₀, e₀]
  have he_mult : G'.sym2Mult e = G.sym2Mult e + 1 :=
    G.sym2Mult_replaceChoice_eq hT₀ hmem hdiag hne
  have he₀_mult : G'.sym2Mult e₀ = G.sym2Mult e₀ - 1 := by
    have h : G'.sym2Mult e₀ + 1 = G.sym2Mult e₀ :=
      G.sym2Mult_replaceChoice_self hT₀ hmem hdiag hne
    omega
  have hother : ∀ f ∈ D \ {e, e₀}, G'.sym2Mult f = G.sym2Mult f := fun f hf ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    exact G.sym2Mult_replaceChoice_ne hT₀ hmem hdiag hf.2.1 hf.2.2
  have hsum (H : TCM V) : H.tcmWeight α = α ^ H.sym2Mult e + α ^ H.sym2Mult e₀ +
      ∑ f ∈ D \ {e, e₀}, α ^ H.sym2Mult f := by
    rw [tcmWeight_def, ← Finset.sum_sdiff (show {e, e₀} ⊆ D from fun f hf ↦ by
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact heD
      · rw [Finset.mem_singleton.mp hf']; exact he₀D),
      Finset.sum_pair hne]
    ring
  rw [hsum G', hsum G, he_mult, he₀_mult]
  have hrest : ∑ f ∈ D \ {e, e₀}, α ^ G'.sym2Mult f = ∑ f ∈ D \ {e, e₀}, α ^ G.sym2Mult f :=
    Finset.sum_congr rfl fun f hf ↦ congrArg (α ^ ·) (hother f hf)
  rw [hrest]; ring

theorem tcmWeight_nonneg [Fintype V] (G : TCM V) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ G.tcmWeight α := by
  classical rw [tcmWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hα _

end Weight

end TCM

/-! ### Extremal TCM weight `H(m, α)` -/

section Extremal

/-- The maximum exponential edge-multiplicity weight `H(m, α)` over all TCMs on `Fin m`. -/
@[expose] noncomputable def maxTCMWeight (m : ℕ) (α : ℝ) : ℝ :=
  (Finset.univ : Finset (TCM (Fin m))).sup' Finset.univ_nonempty (fun G ↦ G.tcmWeight α)

theorem tcmWeight_le_maxTCMWeight {m : ℕ} (G : TCM (Fin m)) (α : ℝ) :
    G.tcmWeight α ≤ maxTCMWeight m α :=
  Finset.le_sup' (fun G : TCM (Fin m) ↦ G.tcmWeight α) (Finset.mem_univ G)

theorem exists_extremal_tcm (m : ℕ) (α : ℝ) :
    ∃ G : TCM (Fin m), G.tcmWeight α = maxTCMWeight m α := by
  obtain ⟨G, _, hG⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun G : TCM (Fin m) ↦ G.tcmWeight α)
  exact ⟨G, hG.symm⟩

theorem maxTCMWeight_le_iff {m : ℕ} {α B : ℝ} :
    maxTCMWeight m α ≤ B ↔ ∀ G : TCM (Fin m), G.tcmWeight α ≤ B := by
  rw [maxTCMWeight, Finset.sup'_le_iff]; simp

theorem tcmWeight_le_maxTCMWeight_of_card {V : Type*} [Fintype V] (G : TCM V) (α : ℝ) :
    G.tcmWeight α ≤ maxTCMWeight (Fintype.card V) α := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← G.tcmWeight_comap_equiv e α]
  exact tcmWeight_le_maxTCMWeight _ α

namespace TCM

/-- A TCM `G` on a finite vertex type `V` is extremal with respect to `α` if its weight equals
`H(|V|, α)`. -/
@[expose] def IsExtremal {V : Type*} [Fintype V] (G : TCM V) (α : ℝ) : Prop :=
  G.tcmWeight α = maxTCMWeight (Fintype.card V) α

theorem isExtremal_iff_le {V : Type*} [Fintype V] (G : TCM V) (α : ℝ) :
    G.IsExtremal α ↔ ∀ G' : TCM V, G'.tcmWeight α ≤ G.tcmWeight α := by
  rw [IsExtremal]
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  constructor
  · intro h G'
    rw [h]; exact tcmWeight_le_maxTCMWeight_of_card G' α
  · intro h
    refine le_antisymm (tcmWeight_le_maxTCMWeight_of_card G α) ?_
    obtain ⟨G₀, hG₀⟩ := exists_extremal_tcm (Fintype.card V) α
    rw [← hG₀, ← tcmWeight_comap_equiv e.symm G₀ α]
    exact h (G₀.comap e.symm.toEmbedding)

theorem isExtremal_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V)
    (G : TCM V) (α : ℝ) : (G.comap e.toEmbedding).IsExtremal α ↔ G.IsExtremal α := by
  simp only [IsExtremal, tcmWeight_comap_equiv, Fintype.card_congr e]

end TCM

@[simp]
theorem maxTCMWeight_zero (α : ℝ) : maxTCMWeight 0 α = 0 := by
  refine le_antisymm ?_ ?_
  · rw [maxTCMWeight_le_iff]; intro G
    simp [TCM.tcmWeight_def]
  · obtain ⟨G⟩ := TCM.instNonempty (Fin 0)
    have h := tcmWeight_le_maxTCMWeight G α
    simpa [TCM.tcmWeight_def] using h

@[simp]
theorem maxTCMWeight_one (α : ℝ) : maxTCMWeight 1 α = 0 := by
  have hempty : ((Finset.univ : Finset (Sym2 (Fin 1))).filter (¬ ·.IsDiag)) = ∅ := by decide
  refine le_antisymm ?_ ?_
  · rw [maxTCMWeight_le_iff]; intro G
    rw [TCM.tcmWeight_def, hempty, Finset.sum_empty]
  · obtain ⟨G⟩ := TCM.instNonempty (Fin 1)
    have h := tcmWeight_le_maxTCMWeight G α
    rwa [TCM.tcmWeight_def, hempty, Finset.sum_empty] at h

@[simp]
theorem maxTCMWeight_two (α : ℝ) : maxTCMWeight 2 α = 1 := by
  have hG (G : TCM (Fin 2)) : G.tcmWeight α = 1 := by
    rw [TCM.tcmWeight_def]
    have hd : ((Finset.univ : Finset (Sym2 (Fin 2))).filter (¬ ·.IsDiag)) = {s(0, 1)} := by
      decide
    have h01 : G.sym2Mult s(0, 1) = 0 := by
      rw [TCM.sym2Mult_eq_card_filter]
      have hp : (Finset.univ : Finset (Fin 2)).powersetCard 3 = ∅ := by decide
      simp [hp]
    rw [hd, Finset.sum_singleton, h01, pow_zero]
  refine le_antisymm ?_ ?_
  · rw [maxTCMWeight_le_iff]; intro G; exact (hG G).le
  · obtain ⟨G⟩ := TCM.instNonempty (Fin 2)
    simpa [hG G] using tcmWeight_le_maxTCMWeight G α

theorem tcmWeight_fin_three (G : TCM (Fin 3)) (α : ℝ) : G.tcmWeight α = α + 2 := by
  rw [TCM.tcmWeight_def]
  let D := (Finset.univ : Finset (Sym2 (Fin 3))).filter (¬ ·.IsDiag)
  have hD : D = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  have hT0 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have hmult (e : Sym2 (Fin 3)) :
      G.sym2Mult e = if G.choice {0, 1, 2} hT0 = e then 1 else 0 := by
    rw [TCM.sym2Mult_eq_card_filter]
    have hp : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
    rw [hp]
    split_ifs with h
    · simp only [Finset.filter_singleton, hT0, ↓reduceDIte, h, ↓reduceIte, Finset.card_singleton]
    · simp only [Finset.filter_singleton, hT0, ↓reduceDIte, h, ↓reduceIte, Finset.card_empty]
  have hch : G.choice {0, 1, 2} hT0 = s(0, 1) ∨ G.choice {0, 1, 2} hT0 = s(0, 2) ∨
      G.choice {0, 1, 2} hT0 = s(1, 2) := by
    have hnd := G.not_isDiag {0, 1, 2} hT0
    generalize G.choice {0, 1, 2} hT0 = c at hnd
    revert c hnd; decide
  have hsum_eq : ∑ e ∈ D, α ^ G.sym2Mult e =
      α ^ G.sym2Mult s(0, 1) + α ^ G.sym2Mult s(0, 2) + α ^ G.sym2Mult s(1, 2) := by
    rw [hD, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  change ∑ e ∈ D, α ^ G.sym2Mult e = _
  rw [hsum_eq, hmult s(0, 1), hmult s(0, 2), hmult s(1, 2)]
  rcases hch with hc | hc | hc
  · simp only [hc, ↓reduceIte, show ¬ (s(0, 1) : Sym2 (Fin 3)) = s(0, 2) by decide,
      show ¬ (s(0, 1) : Sym2 (Fin 3)) = s(1, 2) by decide]; ring
  · simp only [hc, ↓reduceIte, show ¬ (s(0, 2) : Sym2 (Fin 3)) = s(0, 1) by decide,
      show ¬ (s(0, 2) : Sym2 (Fin 3)) = s(1, 2) by decide]; ring
  · simp only [hc, ↓reduceIte, show ¬ (s(1, 2) : Sym2 (Fin 3)) = s(0, 1) by decide,
      show ¬ (s(1, 2) : Sym2 (Fin 3)) = s(0, 2) by decide]; ring

theorem maxTCMWeight_three (α : ℝ) : maxTCMWeight 3 α = α + 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxTCMWeight_le_iff]; intro G; exact (tcmWeight_fin_three G α).le
  · obtain ⟨G⟩ := TCM.instNonempty (Fin 3)
    simpa [tcmWeight_fin_three G α] using tcmWeight_le_maxTCMWeight G α

theorem maxTCMWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) : 0 ≤ maxTCMWeight m α := by
  obtain ⟨G, hG⟩ := exists_extremal_tcm m α
  exact hG ▸ G.tcmWeight_nonneg hα

end Extremal

end Papers.arxiv_2312_11446
