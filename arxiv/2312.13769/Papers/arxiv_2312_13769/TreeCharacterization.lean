module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Tree Characterizations and Structural Tree Lemmas

Unconditional proofs under standard Lean axioms of:
* The edge-subset characterizations of fixed points and pure 2-cycles on trees
  (Turau 2022, Theorems 1 and 4, cited in `main.tex:401-410`):
  $|\mathcal{F}_{\mathcal{M}}(T)| = 2 |E_{fix}(T)|$ and
  $|\mathcal{P}_{\mathcal{M}}(T)| = 2 |E_{pure}(T)|$ for both minority and majority rules.
* Structural tree lemmas: leaf-count identity, leaf deletion, leaf-pruned tree $T_L$,
  unique parent in a rooted tree, and existence of a deepest leaf and its parent.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Edge-Subset Characterization of Fixed Points and Pure 2-Cycles -/

/-- The set of bichromatic edges of `G` under coloring `c`: edges whose endpoints have
distinct colors. -/
def bichromaticEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun u v ↦ c u != c v, fun u v ↦ by
    dsimp only; cases c u <;> cases c v <;> rfl⟩ e = true)

/-- The set of monochromatic edges of `G` under coloring `c`: edges whose endpoints have
the same color. -/
def monochromaticEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun u v ↦ c u == c v, fun u v ↦ by
    dsimp only; cases c u <;> cases c v <;> rfl⟩ e = true)

private lemma mem_bichromaticEdges_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {u v : V} :
    s(u, v) ∈ bichromaticEdges G c ↔ G.Adj u v ∧ c u ≠ c v := by
  simp [bichromaticEdges]

private lemma mem_monochromaticEdges_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {u v : V} :
    s(u, v) ∈ monochromaticEdges G c ↔ G.Adj u v ∧ c u = c v := by
  simp [monochromaticEdges]

private lemma bichromaticEdges_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    bichromaticEdges G c ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

private lemma monochromaticEdges_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    monochromaticEdges G c ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

private lemma edgeDeg_bichromaticEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) :
    edgeDeg (bichromaticEdges G c) v = (colorNeighbors G c v (!c v)).card := by
  rw [edgeDeg_eq_card_filter]
  refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    have hspec : s(v, Sym2.Mem.other he.2) = e := Sym2.other_spec he.2
    have he' := he.1
    rw [← hspec, mem_bichromaticEdges_pair] at he'
    rw [mem_colorNeighbors]
    refine ⟨he'.1, ?_⟩
    cases h1 : c v <;> cases h2 : c (Sym2.Mem.other he.2) <;> simp_all
  · intro e₁ he₁ e₂ he₂ h
    have h1 := Sym2.other_spec (Finset.mem_filter.mp he₁).2
    have h2 := Sym2.other_spec (Finset.mem_filter.mp he₂).2
    rw [← h1, ← h2, h]
  · intro w hw
    rw [mem_colorNeighbors] at hw
    refine ⟨s(v, w), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_bichromaticEdges_pair]
      refine ⟨⟨hw.1, ?_⟩, Sym2.mem_mk_left v w⟩
      cases h1 : c v <;> simp_all
    · have hs := Sym2.other_spec (Sym2.mem_mk_left v w)
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨hvw, _⟩
      · exact h
      · exact False.elim (hw.1.ne hvw)

private lemma edgeDeg_monochromaticEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (v : V) :
    edgeDeg (monochromaticEdges G c) v = (colorNeighbors G c v (c v)).card := by
  rw [edgeDeg_eq_card_filter]
  refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    have hspec : s(v, Sym2.Mem.other he.2) = e := Sym2.other_spec he.2
    have he' := he.1
    rw [← hspec, mem_monochromaticEdges_pair] at he'
    rw [mem_colorNeighbors]
    exact ⟨he'.1, he'.2.symm⟩
  · intro e₁ he₁ e₂ he₂ h
    have h1 := Sym2.other_spec (Finset.mem_filter.mp he₁).2
    have h2 := Sym2.other_spec (Finset.mem_filter.mp he₂).2
    rw [← h1, ← h2, h]
  · intro w hw
    rw [mem_colorNeighbors] at hw
    refine ⟨s(v, w), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_monochromaticEdges_pair]
      exact ⟨⟨hw.1, hw.2.symm⟩, Sym2.mem_mk_left v w⟩
    · have hs := Sym2.other_spec (Sym2.mem_mk_left v w)
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨hvw, _⟩
      · exact h
      · exact False.elim (hw.1.ne hvw)

private lemma isFixedPoint_minority_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} :
    IsFixedPoint G .minority c ↔ monochromaticEdges G c ∈ eFix G := by
  rw [isFixedPoint_iff, mem_eFix_iff, isFLegal_iff]
  refine ⟨fun h ↦ ⟨monochromaticEdges_subset G c, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · have hv := step_minority_eq_self_iff.mp (h v)
    have hsum := card_colorNeighbors_add_not G c v (c v)
    rw [edgeDeg_monochromaticEdges]
    omega
  · have hv := h v
    rw [edgeDeg_monochromaticEdges] at hv
    have hsum := card_colorNeighbors_add_not G c v (c v)
    exact step_minority_eq_self_iff.mpr (by omega)

private lemma isFixedPoint_majority_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} :
    IsFixedPoint G .majority c ↔ bichromaticEdges G c ∈ eFix G := by
  rw [isFixedPoint_iff, mem_eFix_iff, isFLegal_iff]
  refine ⟨fun h ↦ ⟨bichromaticEdges_subset G c, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · have hv := step_majority_eq_self_iff.mp (h v)
    have hsum := card_colorNeighbors_add_not G c v (c v)
    rw [edgeDeg_bichromaticEdges]
    omega
  · have hv := h v
    rw [edgeDeg_bichromaticEdges] at hv
    have hsum := card_colorNeighbors_add_not G c v (c v)
    exact step_majority_eq_self_iff.mpr (by omega)

private lemma isPureTwoCycle_minority_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} :
    IsPureTwoCycle G .minority c ↔ bichromaticEdges G c ∈ ePure G := by
  rw [isPureTwoCycle_iff_forall_step_ne, mem_ePure_iff, isPLegal_iff]
  refine ⟨fun h ↦ ⟨bichromaticEdges_subset G c, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · have hv : ¬(colorNeighbors G c v (c v)).card ≤ (colorNeighbors G c v (!c v)).card :=
      mt step_minority_eq_self_iff.mpr (h v)
    have hsum := card_colorNeighbors_add_not G c v (c v)
    rw [edgeDeg_bichromaticEdges]
    omega
  · have hv := h v
    rw [edgeDeg_bichromaticEdges] at hv
    have hsum := card_colorNeighbors_add_not G c v (c v)
    exact mt step_minority_eq_self_iff.mp (by omega)

private lemma isPureTwoCycle_majority_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} :
    IsPureTwoCycle G .majority c ↔ monochromaticEdges G c ∈ ePure G := by
  rw [isPureTwoCycle_iff_forall_step_ne, mem_ePure_iff, isPLegal_iff]
  refine ⟨fun h ↦ ⟨monochromaticEdges_subset G c, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · have hv : ¬(colorNeighbors G c v (!c v)).card ≤ (colorNeighbors G c v (c v)).card :=
      mt step_majority_eq_self_iff.mpr (h v)
    have hsum := card_colorNeighbors_add_not G c v (c v)
    rw [edgeDeg_monochromaticEdges]
    omega
  · have hv := h v
    rw [edgeDeg_monochromaticEdges] at hv
    have hsum := card_colorNeighbors_add_not G c v (c v)
    exact mt step_majority_eq_self_iff.mp (by omega)

private lemma exists_coloring_bichromaticEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : V) (b : Bool)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    ∃ c : V → Bool, c r = b ∧ bichromaticEdges G c = F := by
  classical
  have hpath : ∀ v : V, ∃ p : G.Walk r v, p.IsPath := fun v ↦ hT.connected.exists_isPath r v
  let P : ∀ v : V, G.Walk r v := fun v ↦ (hpath v).choose
  have hP : ∀ v : V, (P v).IsPath := fun v ↦ (hpath v).choose_spec
  let c : V → Bool := fun v ↦ xor b (decide (Odd ((P v).edges.countP (fun e ↦ e ∈ F))))
  refine ⟨c, ?_, ?_⟩
  · have hPr : P r = Walk.nil := by
      have := hT.isAcyclic.subsingleton_path r r
      exact congrArg Subtype.val (Subsingleton.elim (⟨P r, hP r⟩ : G.Path r r)
        ⟨Walk.nil, Walk.IsPath.nil⟩)
    simp [c, hPr]
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_bichromaticEdges_pair]
      constructor
      · rintro ⟨huv, hc⟩
        by_contra heF
        have hstep : (P u).edges.countP (fun x ↦ x ∈ F) = (P v).edges.countP (fun x ↦ x ∈ F) := by
          by_cases hu : u ∈ (P v).support
          · have hcat := hT.isAcyclic.path_concat (hP u) (hP v) huv hu
            rw [hcat, Walk.edges_concat, List.concat_eq_append, List.countP_append]
            simp [heF]
          · have hv : v ∈ (P u).support :=
              hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
                (hP u) (hP v) huv hu
            have hcat := hT.isAcyclic.path_concat (hP v) (hP u) huv.symm hv
            rw [hcat, Walk.edges_concat, List.concat_eq_append, List.countP_append]
            have hsym : s(v, u) ∉ F := by rwa [Sym2.eq_swap]
            simp [hsym]
        exact hc (by simp [c, hstep])
      · intro heF
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hF heF)
        refine ⟨huv, ?_⟩
        by_cases hu : u ∈ (P v).support
        · have hcat := hT.isAcyclic.path_concat (hP u) (hP v) huv hu
          have hcnt : (P v).edges.countP (fun x ↦ x ∈ F) =
              (P u).edges.countP (fun x ↦ x ∈ F) + 1 := by
            rw [hcat, Walk.edges_concat, List.concat_eq_append, List.countP_append]
            simp [heF]
          simp only [c, hcnt]
          cases b <;> cases Nat.even_or_odd ((P u).edges.countP (fun x ↦ x ∈ F)) with
          | inl h =>
            have h1 : ¬Odd ((P u).edges.countP (fun x ↦ x ∈ F)) := Nat.not_odd_iff_even.mpr h
            have h2 : Odd ((P u).edges.countP (fun x ↦ x ∈ F) + 1) := h.add_one
            simp [h1, h2]
          | inr h =>
            have h2 : ¬Odd ((P u).edges.countP (fun x ↦ x ∈ F) + 1) :=
              Nat.not_odd_iff_even.mpr h.add_one
            simp [h, h2]
        · have hv : v ∈ (P u).support :=
            hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
              (hP u) (hP v) huv hu
          have hcat := hT.isAcyclic.path_concat (hP v) (hP u) huv.symm hv
          have hsym : s(v, u) ∈ F := by rwa [Sym2.eq_swap]
          have hcnt : (P u).edges.countP (fun x ↦ x ∈ F) =
              (P v).edges.countP (fun x ↦ x ∈ F) + 1 := by
            rw [hcat, Walk.edges_concat, List.concat_eq_append, List.countP_append]
            simp [hsym]
          simp only [c, hcnt]
          cases b <;> cases Nat.even_or_odd ((P v).edges.countP (fun x ↦ x ∈ F)) with
          | inl h =>
            have h1 : ¬Odd ((P v).edges.countP (fun x ↦ x ∈ F)) := Nat.not_odd_iff_even.mpr h
            have h2 : Odd ((P v).edges.countP (fun x ↦ x ∈ F) + 1) := h.add_one
            simp [h1, h2]
          | inr h =>
            have h2 : ¬Odd ((P v).edges.countP (fun x ↦ x ∈ F) + 1) :=
              Nat.not_odd_iff_even.mpr h.add_one
            simp [h, h2]

private lemma eq_of_bichromaticEdges_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (r : V)
    {c₁ c₂ : V → Bool} (hr : c₁ r = c₂ r)
    (heq : bichromaticEdges G c₁ = bichromaticEdges G c₂) : c₁ = c₂ := by
  funext v
  obtain ⟨p⟩ := hconn r v
  induction p with
  | nil => exact hr
  | @cons u w z huw _ ih =>
    apply ih
    have hmem : s(u, w) ∈ bichromaticEdges G c₁ ↔ s(u, w) ∈ bichromaticEdges G c₂ := by rw [heq]
    rw [mem_bichromaticEdges_pair, mem_bichromaticEdges_pair] at hmem
    have hiff : c₁ u ≠ c₁ w ↔ c₂ u ≠ c₂ w := by tauto
    rw [hr] at hiff
    cases h1 : c₁ w <;> cases h2 : c₂ w <;> cases h3 : c₂ u <;> simp_all

private lemma monochromaticEdges_eq_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    monochromaticEdges G c = G.edgeFinset \ bichromaticEdges G c := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_sdiff, mem_monochromaticEdges_pair, mem_bichromaticEdges_pair,
      SimpleGraph.mem_edgeFinset]
    tauto

private lemma card_colorings_bichromatic_in {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (S : Finset (Finset (Sym2 V))) (hS : ∀ F ∈ S, F ⊆ G.edgeFinset) :
    (Finset.univ.filter (fun c : V → Bool ↦ bichromaticEdges G c ∈ S)).card = 2 * S.card := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have hcard : ((Finset.univ : Finset Bool) ×ˢ S).card = 2 * S.card := by
    rw [Finset.card_product]
    simp
  rw [← hcard]
  refine Finset.card_bij (fun c _ ↦ (c r, bichromaticEdges G c)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hc.2⟩
  · intro c₁ _ c₂ _ heq
    have h1 : c₁ r = c₂ r := congrArg Prod.fst heq
    have h2 : bichromaticEdges G c₁ = bichromaticEdges G c₂ := congrArg Prod.snd heq
    exact eq_of_bichromaticEdges_eq hT.connected r h1 h2
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
    obtain ⟨c, hcr, hcb⟩ := exists_coloring_bichromaticEdges hT r p.1 (hS p.2 hp2)
    refine ⟨c, ?_, Prod.ext hcr hcb⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcb ▸ hp2⟩

private lemma card_colorings_monochromatic_in {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (S : Finset (Finset (Sym2 V))) (hS : ∀ F ∈ S, F ⊆ G.edgeFinset) :
    (Finset.univ.filter (fun c : V → Bool ↦ monochromaticEdges G c ∈ S)).card = 2 * S.card := by
  let S' : Finset (Finset (Sym2 V)) := S.image (fun F ↦ G.edgeFinset \ F)
  have hS' : ∀ F' ∈ S', F' ⊆ G.edgeFinset := by
    intro F' hF'
    rcases Finset.mem_image.mp hF' with ⟨F, _, rfl⟩
    exact Finset.sdiff_subset
  have hcardS : S'.card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro F₁ hF₁ F₂ hF₂ heq
    dsimp only at heq
    have h1 : G.edgeFinset \ (G.edgeFinset \ F₁) = F₁ := Finset.sdiff_sdiff_eq_self (hS F₁ hF₁)
    have h2 : G.edgeFinset \ (G.edgeFinset \ F₂) = F₂ := Finset.sdiff_sdiff_eq_self (hS F₂ hF₂)
    rw [← h1, ← h2, heq]
  have hfilt : Finset.univ.filter (fun c : V → Bool ↦ monochromaticEdges G c ∈ S) =
      Finset.univ.filter (fun c : V → Bool ↦ bichromaticEdges G c ∈ S') := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', Finset.mem_image]
    constructor
    · intro h
      refine ⟨monochromaticEdges G c, h, ?_⟩
      rw [monochromaticEdges_eq_sdiff, Finset.sdiff_sdiff_eq_self (bichromaticEdges_subset G c)]
    · rintro ⟨F, hF, heq⟩
      have h1 : monochromaticEdges G c = F := by
        rw [monochromaticEdges_eq_sdiff, ← heq, Finset.sdiff_sdiff_eq_self (hS F hF)]
      rwa [h1]
  rw [hfilt, card_colorings_bichromatic_in hT S' hS', hcardS]

/-- **Turau (2022), Theorem 1** (cited at `main.tex:401-402`): for any finite tree $T$ and either
update rule $\mathcal{M} \in \{\mathcal{MIN}, \mathcal{MAJ}\}$,
$|\mathcal{F}_{\mathcal{M}}(T)| = 2 |E_{fix}(T)|$. -/
theorem card_fixedPoints_eq_two_mul_card_eFix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : Rule) :
    (fixedPoints G r).card = 2 * (eFix G).card := by
  have hsub : ∀ F ∈ eFix G, F ⊆ G.edgeFinset := fun F hF ↦ (isFLegal_iff.mp (mem_eFix_iff.mp hF)).1
  cases r with
  | minority =>
    have hfilt : fixedPoints G .minority =
        Finset.univ.filter (fun c : V → Bool ↦ monochromaticEdges G c ∈ eFix G) := by
      ext c
      simp [mem_fixedPoints_iff, isFixedPoint_minority_iff]
    rw [hfilt, card_colorings_monochromatic_in hT (eFix G) hsub]
  | majority =>
    have hfilt : fixedPoints G .majority =
        Finset.univ.filter (fun c : V → Bool ↦ bichromaticEdges G c ∈ eFix G) := by
      ext c
      simp [mem_fixedPoints_iff, isFixedPoint_majority_iff]
    rw [hfilt, card_colorings_bichromatic_in hT (eFix G) hsub]

/-- **Turau (2022), Theorem 4** (cited at `main.tex:408-410`): for any finite tree $T$ and either
update rule $\mathcal{M} \in \{\mathcal{MIN}, \mathcal{MAJ}\}$,
$|\mathcal{P}_{\mathcal{M}}(T)| = 2 |E_{pure}(T)|$. -/
theorem card_pureTwoCycles_eq_two_mul_card_ePure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : Rule) :
    (pureTwoCycles G r).card = 2 * (ePure G).card := by
  have : Nonempty V := hT.connected.nonempty
  have hsub : ∀ F ∈ ePure G, F ⊆ G.edgeFinset := fun F hF ↦
    (isPLegal_iff.mp (mem_ePure_iff.mp hF)).1
  cases r with
  | minority =>
    have hfilt : pureTwoCycles G .minority =
        Finset.univ.filter (fun c : V → Bool ↦ bichromaticEdges G c ∈ ePure G) := by
      ext c
      simp [mem_pureTwoCycles_iff, isPureTwoCycle_minority_iff]
    rw [hfilt, card_colorings_bichromatic_in hT (ePure G) hsub]
  | majority =>
    have hfilt : pureTwoCycles G .majority =
        Finset.univ.filter (fun c : V → Bool ↦ monochromaticEdges G c ∈ ePure G) := by
      ext c
      simp [mem_pureTwoCycles_iff, isPureTwoCycle_majority_iff]
    rw [hfilt, card_colorings_monochromatic_in hT (ePure G) hsub]

/-! ### Part 2: Structural Tree Lemmas -/

/-- The classical leaf-counting identity for trees on $n \ge 2$ vertices (`main.tex:670`):
the number of leaves equals $2 + \sum_{\deg(v) \ge 3} (\deg(v) - 2)$. -/
theorem card_leaves_eq_two_add_sum_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (leaves G).card = 2 + ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      (G.degree v - 2) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge := hT.card_edgeFinset
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hpos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    have hmin := hT.minDegree_eq_one_of_nontrivial
    have := G.minDegree_le_degree v
    omega
  let s1 := Finset.univ.filter (fun v : V ↦ G.degree v = 1)
  let s2 := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
  let s3 := Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v)
  have h12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [s1, s2, Finset.mem_filter] at h1 h2; omega
  have h123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro v h1 h3
    simp only [Finset.mem_union, s1, s2, s3, Finset.mem_filter] at h1 h3; omega
  have hunion : (s1 ∪ s2) ∪ s3 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, s1, s2, s3, Finset.mem_filter,
      true_and]
    have := hpos v; omega
  have hsum_deg : ∑ v : V, G.degree v = s1.card + 2 * s2.card + ∑ v ∈ s3, G.degree v := by
    rw [← hunion, Finset.sum_union h123, Finset.sum_union h12]
    have hs1 : ∑ v ∈ s1, G.degree v = s1.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
        smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ s2, G.degree v = 2 * s2.card := by
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [hs1, hs2]
  have hcard_univ : Fintype.card V = s1.card + s2.card + s3.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint h123,
      Finset.card_union_of_disjoint h12]
  have hsum_sub : (∑ v ∈ s3, (G.degree v - 2)) + 2 * s3.card = ∑ v ∈ s3, G.degree v := by
    have h2s3 : 2 * s3.card = ∑ _v ∈ s3, 2 := by simp [mul_comm]
    rw [h2s3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hge := (Finset.mem_filter.mp hv).2
    omega
  have hs1_eq : leaves G = s1 := by
    ext v; simp [s1, mem_leaves_iff]
  change (leaves G).card = 2 + ∑ v ∈ s3, (G.degree v - 2)
  rw [hs1_eq]
  omega

/-- Deleting a leaf `v` from a tree `G` yields a tree `G.induce {v}ᶜ`. -/
theorem isTree_induce_compl_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {v : V} (hv : G.degree v = 1) :
    (G.induce ({v}ᶜ : Set V)).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩

/-- Deleting a vertex `v` decreases the degree of its neighbors by `1` and leaves all other
degrees unchanged. -/
theorem degree_induce_compl_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (u : ({v}ᶜ : Set V))
    [Fintype ((G.induce ({v}ᶜ : Set V)).neighborSet u)] :
    (G.induce ({v}ᶜ : Set V)).degree u =
      if G.Adj u.val v then G.degree u.val - 1 else G.degree u.val := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap := SimpleGraph.map_neighborFinset_induce (G := G) (s := ({v}ᶜ : Set V)) u
  have hcard : ((G.induce ({v}ᶜ : Set V)).neighborFinset u).card =
      (G.neighborFinset u.val ∩ ({v}ᶜ : Set V).toFinset).card := by
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map] at hc
    convert hc
  rw [hcard]
  have hset : G.neighborFinset u.val ∩ ({v}ᶜ : Set V).toFinset =
      (G.neighborFinset u.val).erase v := by
    ext w
    simp [Finset.mem_erase, and_comm]
  rw [hset]
  split_ifs with hadj
  · exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u.val v).mpr hadj)
  · rw [Finset.erase_eq_of_notMem]
    intro hmem
    exact hadj ((SimpleGraph.mem_neighborFinset G u.val v).mp hmem)

/-- Removing all leaves from a tree `G` with at least one inner node yields a tree `leafPruned G`
($T_L$ / $T_R$). -/
theorem isTree_leafPruned {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hne : (innerNodes G).Nonempty) : (leafPruned G).IsTree := by
  classical
  have : Nonempty (LeafPrunedVert G) := by
    rcases hne with ⟨v, hv⟩
    exact ⟨⟨v, isInner_iff.mpr (mem_innerNodes_iff.mp hv)⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, isAcyclic_leafPruned hT.isAcyclic⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val b.val
  have hmem : ∀ z ∈ p.support, IsInner G z := by
    intro z hz
    by_cases hza : z = a.val
    · exact hza ▸ a.prop
    · by_cases hzb : z = b.val
      · exact hzb ▸ b.prop
      · have htake_notnil : ¬(p.takeUntil z hz).Nil := fun hn ↦ hza (Walk.Nil.eq hn).symm
        have hdrop_notnil : ¬(p.dropUntil z hz).Nil := fun hn ↦ hzb (Walk.Nil.eq hn)
        let w₁ := (p.takeUntil z hz).penultimate
        let w₂ := (p.dropUntil z hz).snd
        have hadj₁ : G.Adj z w₁ := ((p.takeUntil z hz).adj_penultimate htake_notnil).symm
        have hadj₂ : G.Adj z w₂ := (p.dropUntil z hz).adj_snd hdrop_notnil
        have hw₁_ne_w₂ : w₁ ≠ w₂ := by
          intro heq
          have hw₁_mem : w₁ ∈ (p.takeUntil z hz).support.dropLast := by
            have hpen_mem : w₁ ∈ (p.takeUntil z hz).support :=
              Walk.getVert_mem_support _ _
            have hne_l : (p.takeUntil z hz).support ≠ [] := Walk.support_ne_nil _
            have hlast : (p.takeUntil z hz).support.getLast hne_l = z := Walk.getLast_support _
            have hsp := List.dropLast_append_getLast hne_l
            rw [hlast] at hsp
            have hm2 : w₁ ∈ (p.takeUntil z hz).support.dropLast ++ [z] := by rwa [hsp]
            rcases List.mem_append.mp hm2 with h | h
            · exact h
            · simp [hadj₁.ne.symm] at h
          have hw₂_mem : w₂ ∈ (p.dropUntil z hz).support.tail := by
            cases hq : p.dropUntil z hz with
            | nil => exact False.elim (hdrop_notnil (by rw [hq]; exact Walk.Nil.nil))
            | cons h_adj q' =>
              simp [w₂, hq, Walk.support_cons]
          have hnodup := hp.support_nodup
          rw [← p.take_spec hz, Walk.support_append] at hnodup
          have hw₁_in_sup : w₁ ∈ (p.takeUntil z hz).support := List.dropLast_subset _ hw₁_mem
          exact (List.nodup_append.mp hnodup).2.2 w₁ hw₁_in_sup w₂ hw₂_mem heq
        have hpair : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset z := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact hadj₁
          · exact hadj₂
        have h2 : 2 ≤ (G.neighborFinset z).card := by
          calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hw₁_ne_w₂).symm
            _ ≤ (G.neighborFinset z).card := Finset.card_le_card hpair
        rw [isInner_iff, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact h2
  rw [leafPruned_eq_induce]
  exact ⟨p.induce {v : V | IsInner G v} hmem⟩

/-- On any tree `G` with a root `root` and any vertex `v ≠ root`, `v` has a unique
neighbor `p` with `G.dist root p + 1 = G.dist root v`. -/
theorem exists_unique_parent_of_ne_root {V : Type*}
    {G : SimpleGraph V} (hT : G.IsTree) (root v : V) (hvr : v ≠ root) :
    ∃! p : V, G.Adj v p ∧ G.dist root p + 1 = G.dist root v := by
  obtain ⟨q, hq, hlen⟩ := (hT.connected root v).exists_path_of_dist
  have hnotnil : ¬q.Nil := fun hn ↦ hvr (Walk.Nil.eq hn).symm
  let p := q.penultimate
  have hadj : G.Adj p v := q.adj_penultimate hnotnil
  have hdp : G.dist root p + 1 = G.dist root v := by
    obtain ⟨q', hq', hq'len⟩ := (hT.connected root p).exists_path_of_dist
    have hp_mem : p ∈ q.support := Walk.getVert_mem_support q _
    have hcat := hT.isAcyclic.path_concat hq' hq hadj hp_mem
    have : q.length = q'.length + 1 := by rw [hcat, Walk.length_concat]
    omega
  refine ⟨p, ⟨hadj.symm, hdp⟩, fun p' ⟨hadj', hdp'⟩ ↦ ?_⟩
  obtain ⟨q', hq', hq'len⟩ := (hT.connected root p').exists_path_of_dist
  by_cases hv_in : v ∈ q'.support
  · have hcat := hT.isAcyclic.path_concat hq hq' hadj' hv_in
    have : q'.length = q.length + 1 := by rw [hcat, Walk.length_concat]
    omega
  · have hp'_in : p' ∈ q.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hq' hadj' hv_in
    exact hT.isAcyclic.eq_penultimate_of_adj_end hq hadj' hp'_in

/-- In any finite tree `G` with a chosen vertex `root` and a vertex at distance at least `2`
from `root`, choosing a vertex `v` of maximum distance from `root` yields a leaf `v` whose
unique neighbor `w` satisfies `w ≠ root`, `G.dist root w + 1 = G.dist root v`, and every
child of `w` is a leaf of `G`. -/
theorem exists_deepest_leaf_and_parent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (root : V) (hnt : ∃ x : V, 2 ≤ G.dist root x) :
    ∃ v w : V, G.Adj v w ∧ G.degree v = 1 ∧ w ≠ root ∧
      G.dist root w + 1 = G.dist root v ∧
      (∀ z : V, G.Adj w z → G.dist root z = G.dist root w + 1 → G.degree z = 1) := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty := ⟨root, Finset.mem_univ _⟩
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x ↦ G.dist root x) hne
  obtain ⟨x₀, hx₀⟩ := hnt
  have hdv_ge2 : 2 ≤ G.dist root v := hx₀.trans (hv_max x₀ (Finset.mem_univ _))
  have hvr : v ≠ root := by
    intro h; subst h; simp at hdv_ge2
  obtain ⟨w, ⟨hvw, hdw⟩, _⟩ := exists_unique_parent_of_ne_root hT root v hvr
  have hwr : w ≠ root := by
    intro h; subst h; simp at hdw; omega
  have hleaf_of_max : ∀ z : V, G.dist root z = G.dist root v → G.degree z = 1 := by
    intro z hz
    have hzr : z ≠ root := by intro h; subst h; simp at hz; omega
    obtain ⟨pz, ⟨hzp, hdpz⟩, hpz_uniq⟩ := exists_unique_parent_of_ne_root hT root z hzr
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset z = {pz} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hzy
        have hstep := hT.dist_eq_dist_add_one_of_adj root hzy
        rcases hstep with h1 | h2
        · exact hpz_uniq y ⟨hzy, h1.symm⟩
        · have hle := hv_max y (Finset.mem_univ _)
          omega
      · rintro rfl; exact hzp
    rw [hnf, Finset.card_singleton]
  refine ⟨v, w, hvw, hleaf_of_max v rfl, hwr, hdw, fun z _ hdz ↦ ?_⟩
  exact hleaf_of_max z (by omega)

end Papers.arxiv_2312_13769
