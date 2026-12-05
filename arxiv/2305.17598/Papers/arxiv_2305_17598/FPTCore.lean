module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Foundations.Data.List.SelectDistinct
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card

/-!
# Shared polynomial-time checkers and XP membership for Local, Global, and Robust ECC

This module provides polynomial-time Boolean checkers for zero-mistake satisfiability of an
`EncodedHypergraph` under an edge-deletion bitmask `delE : List Bool`, together with the
exhaustive-search slicewise-polynomial (`XP`) algorithms parameterized by the mistake bound `t`
noted at the start of Section 5 of Crane–Lavallee–Sullivan–Veldt (`arXiv:2305.17598`).

## Main definitions

* `Papers.arxiv_2305_17598.distinctVerts`, `Papers.arxiv_2305_17598.distinctColors`:
  deduplicated vertex and edge-color lists of an `EncodedHypergraph`.
* `Papers.arxiv_2305_17598.maskToEdgeSet`: edge-deletion finset encoded by a Boolean mask.
* `Papers.arxiv_2305_17598.activeIncColors`: distinct colors of undeleted edges incident to `v`.
* `Papers.arxiv_2305_17598.canSatisfyLocalBool`,
  `Papers.arxiv_2305_17598.canSatisfyGlobalBool`,
  `Papers.arxiv_2305_17598.canSatisfyRobustBool`: polynomial-time checkers matching
  `CanSatisfyLocal`, `CanSatisfyGlobal`, and `CanSatisfyRobust`.

## Main results

* `Papers.arxiv_2305_17598.LocalECC_mem_XP`: `LocalECC ∈ XP` with respect to `t`.
* `Papers.arxiv_2305_17598.GlobalECC_mem_XP`: `GlobalECC ∈ XP` with respect to `t`.
* `Papers.arxiv_2305_17598.RobustECC_mem_XP`: `RobustECC ∈ XP` with respect to `t`.
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Deduplicated vertices, colors, and edge-deletion bitmasks -/

/-- Deduplicated declared vertices of `H`. -/
def distinctVerts (H : EncodedHypergraph) : List ℕ :=
  selectDistinct H.vertices (List.replicate H.vertices.length true)

/-- Deduplicated edge colors occurring in `H`. -/
def distinctColors (H : EncodedHypergraph) : List ℕ :=
  selectDistinct (H.edges.map Prod.snd) (List.replicate (H.edges.map Prod.snd).length true)

/-- Edge-deletion finset represented by a Boolean mask `delE` (bit `i` true iff edge `i` is
deleted). -/
def maskToEdgeSet (H : EncodedHypergraph) (delE : List Bool) : Finset (Fin H.edges.length) :=
  Finset.univ.filter fun e ↦ delE.getD e.1 false = true

/-- Deduplicated colors of undeleted hyperedges incident to `v` under mask `delE`. -/
def activeIncColors (H : EncodedHypergraph) (delE : List Bool) (v : ℕ) : List ℕ :=
  let raw := (H.edges.zipIdx.filter fun p ↦ !(delE.getD p.2 false) && decide (v ∈ p.1.1)).map
    fun p ↦ p.1.2
  selectDistinct raw (List.replicate raw.length true)

/-- Set bit `i` of a bitmask `bs` to `true`, keeping the length unchanged. -/
def setBit (bs : List Bool) (i : ℕ) : List Bool :=
  bs.set i true

theorem mem_distinctVerts {H : EncodedHypergraph} {v : ℕ} :
    v ∈ distinctVerts H ↔ v ∈ H.vertices :=
  mem_selectDistinct_replicate

theorem nodup_distinctVerts (H : EncodedHypergraph) : (distinctVerts H).Nodup :=
  nodup_selectDistinct _ _

theorem toFinset_distinctVerts (H : EncodedHypergraph) :
    (distinctVerts H).toFinset = H.toEdgeColoredHypergraph.verts := by
  rw [EncodedHypergraph.toEdgeColoredHypergraph_verts]
  ext v
  simp only [List.mem_toFinset, mem_distinctVerts]

theorem mem_distinctColors {H : EncodedHypergraph} {c : ℕ} :
    c ∈ distinctColors H ↔ c ∈ H.edges.map Prod.snd :=
  mem_selectDistinct_replicate

theorem nodup_distinctColors (H : EncodedHypergraph) : (distinctColors H).Nodup :=
  nodup_selectDistinct _ _

theorem length_distinctColors_le (H : EncodedHypergraph) :
    (distinctColors H).length ≤ H.edges.length := by
  rw [distinctColors, length_selectDistinct_replicate]
  exact (List.toFinset_card_le _).trans (by simp)

theorem mem_maskToEdgeSet_iff {H : EncodedHypergraph} {delE : List Bool}
    {e : Fin H.edges.length} :
    e ∈ maskToEdgeSet H delE ↔ delE.getD e.1 false = true := by
  simp [maskToEdgeSet]

theorem count_true_eq_card_fin (l : List Bool) :
    l.count true = (Finset.univ.filter fun i : Fin l.length ↦ l.getD i.1 false = true).card := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    rw [List.count_cons, ih]
    have hsplit : (Finset.univ.filter fun i : Fin (b :: tl).length ↦
        (b :: tl).getD i.1 false = true) =
        (if b = true then {0} else ∅) ∪
          (Finset.univ.filter fun i : Fin tl.length ↦ tl.getD i.1 false = true).image Fin.succ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · split_ifs with hb <;> simp [hb]
      · intro j
        split_ifs with hb <;> simp [Fin.succ_ne_zero]
    rw [hsplit, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Fin.succ_injective _)]
    · cases b <;> simp [Nat.add_comm]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi2
      split_ifs at hi1 with hb
      · exact Fin.succ_ne_zero j (Finset.mem_singleton.1 hi1)
      · simp at hi1

theorem card_maskToEdgeSet_eq_count (H : EncodedHypergraph) (delE : List Bool)
    (hlen : delE.length = H.edges.length) :
    (maskToEdgeSet H delE).card = delE.count true := by
  rw [count_true_eq_card_fin]
  let e : Fin delE.length ≃ Fin H.edges.length := Fin.castOrderIso hlen |>.toEquiv
  refine (Finset.card_bij (fun (i : Fin H.edges.length) _ ↦ e.symm i) ?_ ?_ ?_)
  · intro i hi
    simp only [maskToEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [e] using hi
  · intro _ _ _ _ h
    exact e.symm.injective h
  · intro j hj
    refine ⟨e j, ?_, by simp⟩
    simp only [maskToEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [e] using hj

theorem card_maskToEdgeSet_le_count (H : EncodedHypergraph) (delE : List Bool) :
    (maskToEdgeSet H delE).card ≤ delE.count true := by
  by_cases h0 : delE.length = 0
  · have hemp : maskToEdgeSet H delE = ∅ := by
      ext i
      simp only [mem_maskToEdgeSet_iff, Finset.notMem_empty, iff_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
    simp [hemp]
  · have hpos : 0 < delE.length := Nat.pos_of_ne_zero h0
    rw [count_true_eq_card_fin]
    have hsub : ∀ i ∈ maskToEdgeSet H delE, i.1 < delE.length := by
      intro i hi
      rw [mem_maskToEdgeSet_iff] at hi
      by_contra hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      simp at hi
    refine Finset.card_le_card_of_injOn
      (fun i ↦ if h : i.1 < delE.length then ⟨i.1, h⟩ else ⟨0, hpos⟩) ?_ ?_
    · intro i hi
      have hlt := hsub i hi
      simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_maskToEdgeSet_iff.1 hi
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hsub i₁ hi₁
      have h2 := hsub i₂ hi₂
      simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)

theorem length_setBit (bs : List Bool) (i : ℕ) : (setBit bs i).length = bs.length :=
  List.length_set

theorem count_setBit_le (bs : List Bool) (i : ℕ) :
    (setBit bs i).count true ≤ bs.count true + 1 := by
  unfold setBit
  induction bs generalizing i with
  | nil => simp
  | cons b tl ih =>
    cases i with
    | zero => cases b <;> simp
    | succ j =>
      simp only [List.set_cons_succ, List.count_cons]
      have := ih j
      cases b <;> simp <;> omega

theorem count_setBit_of_false (bs : List Bool) {i : ℕ}
    (hi : i < bs.length) (hf : bs.getD i false = false) :
    (setBit bs i).count true = bs.count true + 1 := by
  unfold setBit
  induction bs generalizing i with
  | nil => simp at hi
  | cons b tl ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hf
      subst hf
      simp
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getD_cons_succ] at hf
      simp only [List.set_cons_succ, List.count_cons, ih hi hf]
      omega

theorem getD_setBit (bs : List Bool) (i j : ℕ) :
    (setBit bs i).getD j false =
      if j = i ∧ i < bs.length then true else bs.getD j false := by
  unfold setBit
  by_cases hj : j < bs.length
  · have hj' : j < (bs.set i true).length := by simpa using hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem_set]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · have hne : j ≠ i := Ne.symm hij
      simp [hij, hne]
  · have hj' : ¬ j < (bs.set i true).length := by simpa using hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    split_ifs with h
    · omega
    · rfl

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {a : α} {idx : ℕ} :
    (a, idx) ∈ l.zipIdx ↔ ∃ h : idx < l.length, l[idx]'h = a := by
  constructor
  · intro h
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem h
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
    exact ⟨hget.2 ▸ hk, hget.2 ▸ hget.1⟩
  · rintro ⟨h, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simpa using h, by simp⟩

theorem mem_activeIncColors_iff {H : EncodedHypergraph} {delE : List Bool} {v c : ℕ}
    (hv : v ∈ H.vertices) :
    c ∈ activeIncColors H delE v ↔
      c ∈ (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).incColors v := by
  rw [activeIncColors, mem_selectDistinct_replicate, EdgeColoredHypergraph.mem_incColors_iff]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨vs, col⟩, idx⟩, ⟨hmem, hnot, hv_vs⟩, rfl⟩
    obtain ⟨hidx, hget⟩ := mem_zipIdx_iff.1 hmem
    let e : Fin H.edges.length := ⟨idx, hidx⟩
    have he_not : e ∉ maskToEdgeSet H delE := by
      dsimp only at hnot
      rw [mem_maskToEdgeSet_iff]
      change delE.getD idx false ≠ true
      rw [hnot]
      decide
    have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
    have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).edges :=
      (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, he_not⟩
    refine ⟨e, he_del, ?_, ?_⟩
    · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
        EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
      exact ⟨by simpa [e, hget] using hv_vs, hv⟩
    · rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      simp [e, hget]
  · rintro ⟨e, he_del, hv_inc, rfl⟩
    obtain ⟨-, he_not⟩ := (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del
    rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
      EncodedHypergraph.mem_toEdgeColoredHypergraph_inc] at hv_inc
    have hfalse : delE.getD e.1 false = false := by
      rw [mem_maskToEdgeSet_iff] at he_not
      cases h : delE.getD e.1 false <;> simp_all
    refine ⟨(H.edges[e], e.1), ⟨mem_zipIdx_iff.2 ⟨e.isLt, rfl⟩, hfalse, hv_inc.1⟩, ?_⟩
    rw [EdgeColoredHypergraph.deleteEdges_color,
      EncodedHypergraph.toEdgeColoredHypergraph_color]

theorem nodup_activeIncColors (H : EncodedHypergraph) (delE : List Bool) (v : ℕ) :
    (activeIncColors H delE v).Nodup :=
  nodup_selectDistinct _ _

theorem length_activeIncColors_eq_chromaticDegree {H : EncodedHypergraph} {delE : List Bool} {v : ℕ}
    (hv : v ∈ H.vertices) :
    (activeIncColors H delE v).length =
      (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).chromaticDegree v := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
  have hnodup : (activeIncColors H delE v).Nodup := nodup_selectDistinct _ _
  have hfin : (activeIncColors H delE v).toFinset =
      (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).incColors v := by
    ext c
    rw [List.mem_toFinset, mem_activeIncColors_iff hv]
  rw [← hfin, List.toFinset_card_of_nodup hnodup]

/-! ### Zero-mistake Boolean checkers -/

/-- Boolean checker for `(H \ delE).CanSatisfyLocal b`. -/
def canSatisfyLocalBool (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) : Bool :=
  (distinctVerts H).all fun v ↦ decide ((activeIncColors H delE v).length ≤ b)

/-- Boolean checker for `(H \ delE).CanSatisfyGlobal b`. -/
def canSatisfyGlobalBool (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) : Bool :=
  decide ((((distinctVerts H).map fun v ↦ (activeIncColors H delE v).length - 1).sum) ≤ b)

/-- Boolean checker for `(H \ delE).CanSatisfyRobust b`. -/
def canSatisfyRobustBool (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) : Bool :=
  decide ((((distinctVerts H).filter fun v ↦ decide (2 ≤ (activeIncColors H delE v).length)).length)
    ≤ b)

theorem canSatisfyLocalBool_eq_true_iff (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) :
    canSatisfyLocalBool H delE b = true ↔
      (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).CanSatisfyLocal b := by
  rw [canSatisfyLocalBool, List.all_eq_true, EdgeColoredHypergraph.canSatisfyLocal_iff]
  constructor
  · intro h v hv
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset] at hv
    have hv' := h v (mem_distinctVerts.2 hv)
    rw [decide_eq_true_eq, length_activeIncColors_eq_chromaticDegree hv] at hv'
    exact hv'
  · intro h v hv
    have hvV := mem_distinctVerts.1 hv
    rw [decide_eq_true_eq, length_activeIncColors_eq_chromaticDegree hvV]
    refine h v ?_
    rw [EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset]
    exact hvV

theorem canSatisfyGlobalBool_eq_true_iff (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) :
    canSatisfyGlobalBool H delE b = true ↔
      (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).CanSatisfyGlobal b := by
  have hne : (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]
    exact H.colors_nonempty
  rw [canSatisfyGlobalBool, decide_eq_true_eq, EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne]
  have hsum : ((distinctVerts H).map fun v ↦ (activeIncColors H delE v).length - 1).sum =
      ∑ v ∈ (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).verts,
        ((H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).chromaticDegree v - 1) := by
    rw [EdgeColoredHypergraph.deleteEdges_verts, ← toFinset_distinctVerts H,
      ← List.sum_toFinset (f := fun v ↦ (activeIncColors H delE v).length - 1)
        (nodup_distinctVerts H)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [List.mem_toFinset, mem_distinctVerts] at hv
    rw [length_activeIncColors_eq_chromaticDegree hv]
  rw [hsum]

theorem canSatisfyRobustBool_eq_true_iff (H : EncodedHypergraph) (delE : List Bool) (b : ℕ) :
    canSatisfyRobustBool H delE b = true ↔
      (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).CanSatisfyRobust b := by
  have hne : (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]
    exact H.colors_nonempty
  rw [canSatisfyRobustBool, decide_eq_true_eq, EdgeColoredHypergraph.canSatisfyRobust_iff _ _ hne]
  have hcard : ((distinctVerts H).filter fun v ↦
        decide (2 ≤ (activeIncColors H delE v).length)).length =
      (@Finset.filter ℕ
        (fun v ↦
          2 ≤ (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).chromaticDegree v)
        (Classical.decPred _)
        (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).verts).card := by
    have hnodup : ((distinctVerts H).filter fun v ↦
        decide (2 ≤ (activeIncColors H delE v).length)).Nodup :=
      (nodup_distinctVerts H).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext v
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      @Finset.mem_filter _ _ (Classical.decPred _), EdgeColoredHypergraph.deleteEdges_verts,
      EncodedHypergraph.toEdgeColoredHypergraph_verts, List.mem_toFinset, mem_distinctVerts]
    constructor
    · rintro ⟨hv, h2⟩
      exact ⟨hv, by rwa [← length_activeIncColors_eq_chromaticDegree hv]⟩
    · rintro ⟨hv, h2⟩
      exact ⟨hv, by rwa [length_activeIncColors_eq_chromaticDegree hv]⟩
  rw [hcard]

/-! ### Polynomial-time computability of the shared checkers -/

theorem computableInPolyTime_distinctVerts :
    ComputableInPolyTime distinctVerts encEncodedHypergraph (encList encNat) := by
  unfold distinctVerts
  have hvs : ComputableInPolyTime (fun H : EncodedHypergraph ↦ H.vertices)
      encEncodedHypergraph (encList encNat) := by fun_prop
  have hrep : ComputableInPolyTime
      (fun H : EncodedHypergraph ↦ List.replicate H.vertices.length true)
      encEncodedHypergraph encBits := by
    have h1 : ComputableInPolyTime
        (fun H : EncodedHypergraph ↦ List.replicate H.vertices.length true)
        encEncodedHypergraph (encList encBool) := by polytime
    exact ComputableInPolyTime.listToBits.comp h1
  exact (computableInPolyTime_selectDistinct encNat).comp (hvs.prod hrep)

theorem computableInPolyTime_distinctColors :
    ComputableInPolyTime distinctColors encEncodedHypergraph (encList encNat) := by
  unfold distinctColors
  have hcs : ComputableInPolyTime (fun H : EncodedHypergraph ↦ H.edges.map Prod.snd)
      encEncodedHypergraph (encList encNat) := by polytime
  have hrep : ComputableInPolyTime
      (fun H : EncodedHypergraph ↦ List.replicate (H.edges.map Prod.snd).length true)
      encEncodedHypergraph encBits := by
    have h1 : ComputableInPolyTime
        (fun H : EncodedHypergraph ↦ List.replicate (H.edges.map Prod.snd).length true)
        encEncodedHypergraph (encList encBool) := by polytime
    exact ComputableInPolyTime.listToBits.comp h1
  exact (computableInPolyTime_selectDistinct encNat).comp (hcs.prod hrep)

theorem computableInPolyTime_setBit :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ setBit p.1 p.2)
      (encPair encBits encUnary) encBits := by
  unfold setBit
  have hlist : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1)
      (encPair encBits encUnary) (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst _ _)
  have hset : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.set p.2 true)
      (encPair encBits encUnary) (encList encBool) :=
    ComputableInPolyTime.listSetWithInput encBool hlist (ComputableInPolyTime.snd _ _)
      (.const true)
  exact ComputableInPolyTime.listToBits.comp hset

theorem computableInPolyTime_activeIncColors :
    ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦ activeIncColors q.1.1 q.1.2 q.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) (encList encNat) := by
  unfold activeIncColors
  let encQ := encPair (encPair encEncodedHypergraph encBits) encNat
  have hH : ComputableInPolyTime (fun q : (EncodedHypergraph × List Bool) × ℕ ↦ q.1.1)
      encQ encEncodedHypergraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hzip : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦ q.1.1.edges.zipIdx)
      encQ (encList (encPair encColoredEdge encUnary)) :=
    (ComputableInPolyTime.zipIdx encColoredEdge).comp
      (computableInPolyTime_encodedHypergraph_edges hH)
  let encQT := encPair encQ (encPair encColoredEdge encUnary)
  have hbit : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × List Bool) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦
        p.1.1.2.getD p.2.2 false)
      encQT encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) false
  have hnot : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × List Bool) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦
        !(p.1.1.2.getD p.2.2 false))
      encQT encBool :=
    ComputableInPolyTime.bool_not.comp hbit
  have hmem : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × List Bool) × ℕ) × ((List ℕ × ℕ) × ℕ) ↦
        decide (p.1.2 ∈ p.2.1.1))
      encQT encBool :=
    ComputableInPolyTime.decide_mem
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have htest := ComputableInPolyTime.bool_and' hnot hmem
  have hflt : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦
        q.1.1.edges.zipIdx.filter fun p ↦ !(q.1.2.getD p.2 false) && decide (q.2 ∈ p.1.1))
      encQ (encList (encPair encColoredEdge encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip htest
  have hraw : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦
        (q.1.1.edges.zipIdx.filter fun p ↦ !(q.1.2.getD p.2 false) && decide (q.2 ∈ p.1.1)).map
          fun p ↦ p.1.2)
      encQ (encList encNat) :=
    ComputableInPolyTime.mapWithInput hflt
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hlen : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦
        ((q.1.1.edges.zipIdx.filter fun p ↦
          !(q.1.2.getD p.2 false) && decide (q.2 ∈ p.1.1)).map fun p ↦ p.1.2).length)
      encQ encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hraw
  have hrep : ComputableInPolyTime
      (fun q : (EncodedHypergraph × List Bool) × ℕ ↦
        List.replicate
          ((q.1.1.edges.zipIdx.filter fun p ↦ !(q.1.2.getD p.2 false) && decide (q.2 ∈ p.1.1)).map
            fun p ↦ p.1.2).length
          true)
      encQ encBits :=
    ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hlen (.const true))
  exact (computableInPolyTime_selectDistinct encNat).comp (hraw.prod hrep)

private theorem computableInPolyTime_activeIncColorsLen :
    ComputableInPolyTime
      (fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦
        (activeIncColors r.1.1.1 r.1.1.2 r.2).length)
      (encPair (encPair (encPair encEncodedHypergraph encBits) encNat) encNat) encUnary := by
  let encHB := encPair encEncodedHypergraph encBits
  let encP := encPair encHB encNat
  let encR := encPair encP encNat
  have h1 : ComputableInPolyTime
      (fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦ (r.1.1, r.2))
      encR (encPair encHB encNat) :=
    ((ComputableInPolyTime.fst encHB encNat).comp (ComputableInPolyTime.fst encP encNat)).prod
      (ComputableInPolyTime.snd encP encNat)
  have h2 := computableInPolyTime_activeIncColors.comp h1
  have h3 := (ComputableInPolyTime.length_list encNat).comp h2
  have heq :
      (fun l : List ℕ ↦ l.length) ∘
        ((fun q : (EncodedHypergraph × List Bool) × ℕ ↦ activeIncColors q.1.1 q.1.2 q.2) ∘
          fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦ (r.1.1, r.2)) =
      fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦
        (activeIncColors r.1.1.1 r.1.1.2 r.2).length := by
    funext ⟨⟨⟨H, delE⟩, b⟩, v⟩
    rfl
  exact heq ▸ h3

private theorem computableInPolyTime_distinctVerts_triple :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ distinctVerts p.1.1)
      (encPair (encPair encEncodedHypergraph encBits) encNat) (encList encNat) :=
  computableInPolyTime_distinctVerts.comp
    ((ComputableInPolyTime.fst encEncodedHypergraph encBits).comp
      (ComputableInPolyTime.fst (encPair encEncodedHypergraph encBits) encNat))

private theorem computableInPolyTime_activeIncColorsLen_bin :
    ComputableInPolyTime
      (fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦
        (activeIncColors r.1.1.1 r.1.1.2 r.2).length)
      (encPair (encPair (encPair encEncodedHypergraph encBits) encNat) encNat) encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_activeIncColorsLen

theorem computableInPolyTime_canSatisfyLocalBool :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ canSatisfyLocalBool p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) encBool := by
  unfold canSatisfyLocalBool
  let encHB := encPair encEncodedHypergraph encBits
  let encP := encPair encHB encNat
  have hb : ComputableInPolyTime (fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦ r.1.2)
      (encPair encP encNat) encNat :=
    (ComputableInPolyTime.snd encHB encNat).comp (ComputableInPolyTime.fst encP encNat)
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : (EncodedHypergraph × List Bool) × ℕ) (v : ℕ) ↦
      decide ((activeIncColors p.1.1 p.1.2 v).length ≤ p.2))
    computableInPolyTime_distinctVerts_triple
    (ComputableInPolyTime.binary_le' computableInPolyTime_activeIncColorsLen_bin hb)

theorem computableInPolyTime_canSatisfyGlobalBool :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ canSatisfyGlobalBool p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) encBool := by
  unfold canSatisfyGlobalBool
  let encHB := encPair encEncodedHypergraph encBits
  have hterm : ComputableInPolyTime
      (fun r : ((EncodedHypergraph × List Bool) × ℕ) × ℕ ↦
        (activeIncColors r.1.1.1 r.1.1.2 r.2).length - 1)
      (encPair (encPair encHB encNat) encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_sub' computableInPolyTime_activeIncColorsLen (.const 1))
  have hsum : ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦
        ((distinctVerts p.1.1).map fun v ↦ (activeIncColors p.1.1 p.1.2 v).length - 1).sum)
      (encPair encHB encNat) encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (p : (EncodedHypergraph × List Bool) × ℕ) (v : ℕ) ↦
          (activeIncColors p.1.1 p.1.2 v).length - 1)
        computableInPolyTime_distinctVerts_triple hterm)
  exact ComputableInPolyTime.binary_le' hsum (ComputableInPolyTime.snd encHB encNat)

theorem computableInPolyTime_canSatisfyRobustBool :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ canSatisfyRobustBool p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) encBool := by
  unfold canSatisfyRobustBool
  let encHB := encPair encEncodedHypergraph encBits
  have htest :=
    ComputableInPolyTime.binary_le' (.const 2) computableInPolyTime_activeIncColorsLen_bin
  have hcnt : ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦
        ((distinctVerts p.1.1).filter fun v ↦
          decide (2 ≤ (activeIncColors p.1.1 p.1.2 v).length)).length)
      (encPair encHB encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (ComputableInPolyTime.filterWithInput
          (test := fun (p : (EncodedHypergraph × List Bool) × ℕ) (v : ℕ) ↦
            decide (2 ≤ (activeIncColors p.1.1 p.1.2 v).length))
          computableInPolyTime_distinctVerts_triple htest))
  exact ComputableInPolyTime.binary_le' hcnt (ComputableInPolyTime.snd encHB encNat)

/-! ### Encoding length bounds and trivial full-deletion satisfaction -/

theorem edges_length_le_encECCInstance (x : ECCInstance) :
    x.graph.edges.length ≤ (encECCInstance x).length := by
  have h1 : x.graph.edges.length ≤ (encList encColoredEdge x.graph.edges).length :=
    length_le_length_encList encColoredEdge x.graph.edges
  have h2 :
      (encList encColoredEdge x.graph.edges).length ≤ (encEncodedHypergraph x.graph).length := by
    rw [encEncodedHypergraph_apply]
    exact length_le_encPair_right (encList encNat) (encList encColoredEdge)
      (x.graph.vertices, x.graph.edges)
  have h3 : (encEncodedHypergraph x.graph).length ≤ (encECCInstance x).length := by
    rw [encECCInstance_apply]
    exact length_le_encPair_left encEncodedHypergraph (encPair encNat encNat)
      (x.graph, (x.t, x.b))
  exact h1.trans (h2.trans h3)

theorem chromaticDegree_deleteEdges_univ (H : EncodedHypergraph) (v : ℕ) :
    (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).chromaticDegree v = 0 := by
  rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors, Finset.card_eq_zero]
  ext c
  simp only [EdgeColoredHypergraph.mem_incColors_iff, Finset.notMem_empty, iff_false, not_exists,
    not_and]
  intro e he_del _ _
  exact ((EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).1 he_del).2 (Finset.mem_univ e)

theorem canSatisfyLocal_deleteEdges_univ (H : EncodedHypergraph) (b : ℕ) :
    (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).CanSatisfyLocal b := by
  rw [EdgeColoredHypergraph.canSatisfyLocal_iff]
  intro v _
  rw [chromaticDegree_deleteEdges_univ]
  exact Nat.zero_le b

theorem canSatisfyGlobal_deleteEdges_univ (H : EncodedHypergraph) (b : ℕ) :
    (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).CanSatisfyGlobal b := by
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _
    (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty)]
  have h0 : ∑ v ∈ (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).verts,
      ((H.toEdgeColoredHypergraph.deleteEdges Finset.univ).chromaticDegree v - 1) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [chromaticDegree_deleteEdges_univ]; rfl
  rw [h0]
  exact Nat.zero_le b

theorem canSatisfyRobust_deleteEdges_univ (H : EncodedHypergraph) (b : ℕ) :
    (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).CanSatisfyRobust b := by
  rw [EdgeColoredHypergraph.canSatisfyRobust_iff _ _
    (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty)]
  have hemp : @Finset.filter ℕ
      (fun v ↦ 2 ≤ (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).chromaticDegree v)
      (Classical.decPred _)
      (H.toEdgeColoredHypergraph.deleteEdges Finset.univ).verts = ∅ := by
    ext v
    rw [@Finset.mem_filter _ _ (Classical.decPred _), chromaticDegree_deleteEdges_univ]
    simp
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le b

/-! ### Generic exhaustive-search `XP` membership in `t` (Section 5) -/

section XP

/-- Bit width needed to enumerate all subsets of size `≤ t` from `m` hyperedges. -/
private def xpBits (m t : ℕ) : ℕ :=
  min m t * m.size

/-- Unpack candidate index `r` into `t'` edge positions in `{0, ..., m}` (where `m` is an
out-of-range sentinel allowing strictly fewer than `t'` deletions). -/
private def xpPositions (m t' r : ℕ) : List ℕ :=
  (BitString.listRows t' m.size (BitString.lowBits (t' * m.size) r)).map
    (BitString.boundedBinaryValue m)

/-- Edge-deletion mask of length `m` determined by candidate `r`. -/
private def xpMask (m t' r : ℕ) : List Bool :=
  (List.range m).map fun i ↦ decide (i ∈ xpPositions m t' r)

/-- Search `N` candidate edge-deletion masks using zero-mistake checker `check`. -/
private def xpSearchPadded (check : EncodedHypergraph → List Bool → ℕ → Bool)
    (x : ECCInstance) (N : ℕ) : Bool :=
  let m := x.graph.edges.length
  if decide (m ≤ x.t) then true
  else (List.range N).any fun r ↦ check x.graph (xpMask m (min m x.t) r) x.b

private theorem xpMask_length (m t' r : ℕ) : (xpMask m t' r).length = m := by
  simp [xpMask]

private theorem xpMask_count_le (m t' r : ℕ) : (xpMask m t' r).count true ≤ t' := by
  have hsub : (Finset.univ.filter fun i : Fin m ↦ decide (i.1 ∈ xpPositions m t' r) = true).image
      Fin.val ⊆ (xpPositions m t' r).toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
    exact List.mem_toFinset.2 hi
  have hcnt : (xpMask m t' r).count true =
      (Finset.univ.filter fun i : Fin m ↦ decide (i.1 ∈ xpPositions m t' r) = true).card := by
    rw [count_true_eq_card_fin]
    have hlen : (xpMask m t' r).length = m := xpMask_length m t' r
    let e : Fin (xpMask m t' r).length ≃ Fin m := Fin.castOrderIso hlen |>.toEquiv
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hget : (xpMask m t' r).getD i.1 false = decide (i.1 ∈ xpPositions m t' r) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        simp [xpMask]
      rw [hget] at hi
      exact hi
    · intro _ _ _ _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjlt : (e.symm j).1 < (xpMask m t' r).length := (e.symm j).isLt
      have hget : (xpMask m t' r).getD (e.symm j).1 false =
          decide ((e.symm j).1 ∈ xpPositions m t' r) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
        simp [xpMask]
      rw [hget]
      exact hj
  rw [hcnt, ← Finset.card_image_of_injective _ Fin.val_injective]
  calc ((Finset.univ.filter fun i : Fin m ↦ decide (i.1 ∈ xpPositions m t' r) = true).image
        Fin.val).card
      ≤ (xpPositions m t' r).toFinset.card := Finset.card_le_card hsub
    _ ≤ (xpPositions m t' r).length := List.toFinset_card_le _
    _ = t' := by simp [xpPositions]

private theorem exists_xpMask_eq (H : EncodedHypergraph) (t' : ℕ)
    (X : Finset (Fin H.edges.length)) (hX : X.card ≤ t') :
    ∃ r < 2 ^ (t' * H.edges.length.size),
      maskToEdgeSet H (xpMask H.edges.length t' r) = X := by
  let m := H.edges.length
  let base : List ℕ := ((List.finRange m).filter fun e ↦ decide (e ∈ X)).map Fin.val
  have hbase_len : base.length = X.card := by
    have hnodup : ((List.finRange m).filter fun e ↦ decide (e ∈ X)).Nodup :=
      (List.nodup_finRange m).filter _
    rw [List.length_map, ← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext e
    simp
  have hbase_mem : ∀ i : Fin m, i.1 ∈ base ↔ i ∈ X := by
    intro i
    simp only [base, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, hval⟩ ↦ Fin.ext hval ▸ he, fun hi ↦ ⟨i, hi, rfl⟩⟩
  let pos0 : List ℕ := base ++ List.replicate (t' - X.card) m
  have hpos0_len : pos0.length = t' := by
    simp only [pos0, List.length_append, List.length_replicate, hbase_len]
    omega
  have hpos0_le : ∀ p ∈ pos0, p ≤ m := by
    intro p hp
    rcases List.mem_append.1 hp with hb | hr
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
      exact e.isLt.le
    · rw [(List.mem_replicate.1 hr).2]
  have hpos0_mem : ∀ i : Fin m, i.1 ∈ pos0 ↔ i ∈ X := by
    intro i
    simp only [pos0, List.mem_append, List.mem_replicate, hbase_mem]
    exact ⟨fun h ↦ h.elim id fun ⟨_, hm⟩ ↦ absurd hm i.isLt.ne, Or.inl⟩
  let words : List (List Bool) := pos0.map (BitString.binaryWord m.size)
  have hwords_len : ∀ w ∈ words, w.length = m.size := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    exact BitString.length_binaryWord (Nat.lt_of_le_of_lt (hpos0_le p hp) (Nat.lt_size_self m))
  let bs : List Bool := words.flatten
  have hbs_len : bs.length = t' * m.size := by
    have hmap : words.map List.length = List.replicate pos0.length m.size := by
      refine List.ext_getElem (by simp [words]) fun idx h1 h2 ↦ ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hwords_len _ (List.getElem_mem _)
    rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul, hpos0_len]
  let r : ℕ := (BitVec.ofBoolListLE bs).toNat
  have hr_lt : r < 2 ^ (t' * m.size) :=
    (BitVec.isLt _).trans_eq (by simp [hbs_len])
  have hlow : BitString.lowBits (t' * m.size) r = bs := by
    refine List.ext_getElem (by simp [hbs_len]) fun j hj1 hj2 ↦ ?_
    simp only [BitString.lowBits, List.getElem_map, List.getElem_range, r, BitVec.testBit_toNat,
      BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  have hpos_eq : xpPositions m t' r = pos0 := by
    rw [xpPositions, hlow]
    refine List.ext_getElem (by simp [hpos0_len]) fun idx h1 h2 ↦ ?_
    simp only [BitString.length_listRows, List.length_map] at h1
    have hidx_words : idx < words.length := by simpa [words, hpos0_len] using h1
    simp only [List.getElem_map, BitString.listRows, List.getElem_range]
    rw [BitString.listRow_flatten hwords_len hidx_words,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_words, Option.getD_some]
    simp only [words, List.getElem_map, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_binaryWord]
    exact Nat.min_eq_right (hpos0_le _ (List.getElem_mem _))
  refine ⟨r, hr_lt, ?_⟩
  ext e
  rw [mem_maskToEdgeSet_iff]
  have hget : (xpMask m t' r).getD e.1 false = decide (e.1 ∈ pos0) := by
    have hlt : e.1 < (xpMask m t' r).length := by rw [xpMask_length]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp [xpMask, hpos_eq]
  rw [hget, decide_eq_true_eq, hpos0_mem]

private theorem computableInPolyTime_xpSearchPadded
    {check : EncodedHypergraph → List Bool → ℕ → Bool}
    (hcheck : ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ check p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) encBool) :
    ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ xpSearchPadded check p.1 p.2)
      (encPair encECCInstance encUnary) encBool := by
  set encP := encPair encECCInstance encUnary
  have hm_un : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.graph.edges.length)
      encP encUnary :=
    (ComputableInPolyTime.length (enc := encColoredEdge)).comp
      (computableInPolyTime_encodedHypergraph_edges
        (computableInPolyTime_eccInstance_graph (ComputableInPolyTime.fst _ _)))
  have ht_bin : ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ p.1.t) encP encNat := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : ECCInstance × ℕ ↦ decide (p.1.graph.edges.length ≤ p.1.t)) encP encBool :=
    ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hm_un) ht_bin
  set encQ := encPair encP encUnary
  have hcand : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        check q.1.1.graph (xpMask q.1.1.graph.edges.length (min q.1.1.graph.edges.length q.1.1.t)
          q.2) q.1.1.b)
      encQ encBool := by
    have hm : ComputableInPolyTime (fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.graph.edges.length)
        encQ encUnary :=
      hm_un.comp (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.t) encQ encNat := by
      fun_prop
    have ht' : ComputableInPolyTime
        (fun q : (ECCInstance × ℕ) × ℕ ↦ min q.1.1.graph.edges.length q.1.1.t) encQ encUnary :=
      ComputableInPolyTime.binary_min_unary' hm ht
    have hs : ComputableInPolyTime
        (fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.graph.edges.length.size) encQ encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hm)
    have hwidth : ComputableInPolyTime
        (fun q : (ECCInstance × ℕ) × ℕ ↦
          min q.1.1.graph.edges.length q.1.1.t * q.1.1.graph.edges.length.size)
        encQ encUnary :=
      ComputableInPolyTime.unary_mul' ht' hs
    have hr_bin : ComputableInPolyTime (fun q : (ECCInstance × ℕ) × ℕ ↦ q.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hlow := ComputableInPolyTime.bitsLow hwidth hr_bin
    have hrows := ComputableInPolyTime.bitsRowsWithInput ht' hs hlow
    have hpos : ComputableInPolyTime
        (fun q : (ECCInstance × ℕ) × ℕ ↦
          xpPositions q.1.1.graph.edges.length (min q.1.1.graph.edges.length q.1.1.t) q.2)
        encQ (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hrows
        (ComputableInPolyTime.bitsBoundedBinaryValueWithInput
          (hm.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    have hmask : ComputableInPolyTime
        (fun q : (ECCInstance × ℕ) × ℕ ↦
          xpMask q.1.1.graph.edges.length (min q.1.1.graph.edges.length q.1.1.t) q.2)
        encQ encBits :=
      ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hm)
        (ComputableInPolyTime.decide_mem
          (hpos.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    exact hcheck.comp (((by fun_prop : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.graph) encQ encEncodedHypergraph).prod hmask).prod
      (by fun_prop))
  have hany : ComputableInPolyTime
      (fun p : ECCInstance × ℕ ↦
        (List.range p.2).any fun r ↦
          check p.1.graph (xpMask p.1.graph.edges.length (min p.1.graph.edges.length p.1.t) r)
            p.1.b)
      encP encBool :=
    ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _)) hcand
  unfold xpSearchPadded
  exact ComputableInPolyTime.ite' hcond (.const true) hany

private theorem mem_XP_of_checker
    {A : Set ECCInstance}
    {P : (x : ECCInstance) → Finset (Fin x.graph.edges.length) → Prop}
    {check : EncodedHypergraph → List Bool → ℕ → Bool}
    (hA : ∀ x, x ∈ A ↔
      ∃ X ⊆ x.graph.toEdgeColoredHypergraph.edges, X.card ≤ x.t ∧ P x X)
    (huniv : ∀ x, P x Finset.univ)
    (hcheck_iff : ∀ x delE, check x.graph delE x.b = true ↔ P x (maskToEdgeSet x.graph delE))
    (hcheck_poly : ComputableInPolyTime
      (fun p : (EncodedHypergraph × List Bool) × ℕ ↦ check p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph encBits) encNat) encBool) :
    A ∈ XP encECCInstance ECCInstance.t := by
  have hν : ComputableInPolyTime (fun x : ECCInstance ↦ xpBits x.graph.edges.length x.t)
      encECCInstance encUnary := by
    have hm : ComputableInPolyTime (fun x : ECCInstance ↦ x.graph.edges.length)
        encECCInstance encUnary :=
      (ComputableInPolyTime.length (enc := encColoredEdge)).comp
        (computableInPolyTime_encodedHypergraph_edges
          (computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'))
    have ht : ComputableInPolyTime (fun x : ECCInstance ↦ x.t) encECCInstance encNat := by fun_prop
    have ht' := ComputableInPolyTime.binary_min_unary' hm ht
    have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hm)
    exact ComputableInPolyTime.unary_mul' ht' hs
  obtain ⟨C, D, hO⟩ := (computableInPolyTime_xpSearchPadded hcheck_poly).exists_computableInO_pad hν
  have hbound (x : ECCInstance) :
      C * 2 ^ (D * xpBits x.graph.edges.length x.t) * ((encECCInstance x).length + 1) ^ D ≤
        C * 2 ^ (D * x.t) * ((encECCInstance x).length + 1) ^ (D * x.t + D) := by
    set L := (encECCInstance x).length
    have hmL : x.graph.edges.length ≤ L := edges_length_le_encECCInstance x
    have h2s : 2 ^ x.graph.edges.length.size ≤ 2 * (L + 1) :=
      (Nat.two_pow_size_le x.graph.edges.length).trans (by omega)
    have hexp : 2 ^ (D * xpBits x.graph.edges.length x.t) ≤ (2 * (L + 1)) ^ (D * x.t) :=
      calc 2 ^ (D * (min x.graph.edges.length x.t * x.graph.edges.length.size))
          = (2 ^ x.graph.edges.length.size) ^ (D * min x.graph.edges.length x.t) := by
            rw [← pow_mul]; ring
        _ ≤ (2 * (L + 1)) ^ (D * x.t) :=
          (Nat.pow_le_pow_left h2s _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D (Nat.min_le_right _ _)))
    calc C * 2 ^ (D * xpBits x.graph.edges.length x.t) * (L + 1) ^ D
        ≤ C * (2 * (L + 1)) ^ (D * x.t) * (L + 1) ^ D := by gcongr
      _ = C * 2 ^ (D * x.t) * (L + 1) ^ (D * x.t + D) := by rw [mul_pow, pow_add]; ring
  refine mem_XP_iff_exists_computableInO.mpr
    ⟨_, fun k ↦ C * 2 ^ (D * k), fun k ↦ D * k + D, hO.mono_le hbound hbound, fun x ↦ ?_⟩
  rw [hA x]
  unfold xpSearchPadded
  dsimp only
  by_cases hmt : x.graph.edges.length ≤ x.t
  · simp only [decide_eq_true hmt, ↓reduceIte, iff_true]
    have hsub : Finset.univ ⊆ x.graph.toEdgeColoredHypergraph.edges := by
      rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
    exact ⟨Finset.univ, hsub, by simpa using hmt, huniv x⟩
  · simp only [decide_eq_false hmt, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
      List.mem_range, hcheck_iff]
    have hmin : min x.graph.edges.length x.t = x.t := Nat.min_eq_right (by omega)
    constructor
    · rintro ⟨X, -, hXt, hPX⟩
      obtain ⟨r, hr_lt, hmask⟩ := exists_xpMask_eq x.graph (min x.graph.edges.length x.t) X
        (by omega)
      exact ⟨r, hr_lt, by rwa [hmask]⟩
    · rintro ⟨r, -, hPr⟩
      have hsub : maskToEdgeSet x.graph (xpMask x.graph.edges.length
            (min x.graph.edges.length x.t) r) ⊆ x.graph.toEdgeColoredHypergraph.edges := by
        rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
        exact Finset.subset_univ _
      have hcard : (maskToEdgeSet x.graph (xpMask x.graph.edges.length
            (min x.graph.edges.length x.t) r)).card ≤ x.t :=
        (card_maskToEdgeSet_le_count _ _).trans ((xpMask_count_le _ _ _).trans (by omega))
      exact ⟨_, hsub, hcard, hPr⟩

/-- **Section 5 (`main.tex:644`)**: `LocalECC` is in `XP` parameterized by the mistake bound `t`. -/
theorem LocalECC_mem_XP : LocalECC ∈ XP encECCInstance ECCInstance.t :=
  mem_XP_of_checker
    (P := fun x X ↦ (x.graph.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyLocal x.b)
    (fun x ↦ by
      rw [mem_LocalECC_iff, EdgeColoredHypergraph.hasLocalSolution_iff_exists_deleteEdges])
    (fun x ↦ canSatisfyLocal_deleteEdges_univ x.graph x.b)
    (fun x delE ↦ canSatisfyLocalBool_eq_true_iff x.graph delE x.b)
    computableInPolyTime_canSatisfyLocalBool

/-- **Section 5 (`main.tex:644`)**: `GlobalECC` is in `XP` parameterized by `t`. -/
theorem GlobalECC_mem_XP : GlobalECC ∈ XP encECCInstance ECCInstance.t :=
  mem_XP_of_checker
    (P := fun x X ↦ (x.graph.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyGlobal x.b)
    (fun x ↦ by
      rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges])
    (fun x ↦ canSatisfyGlobal_deleteEdges_univ x.graph x.b)
    (fun x delE ↦ canSatisfyGlobalBool_eq_true_iff x.graph delE x.b)
    computableInPolyTime_canSatisfyGlobalBool

/-- **Section 5 (`main.tex:644`)**: `RobustECC` is in `XP` parameterized by `t`. -/
theorem RobustECC_mem_XP : RobustECC ∈ XP encECCInstance ECCInstance.t :=
  mem_XP_of_checker
    (P := fun x X ↦ (x.graph.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyRobust x.b)
    (fun x ↦ by
      rw [mem_RobustECC_iff, EdgeColoredHypergraph.hasRobustSolution_iff_exists_deleteEdges])
    (fun x ↦ canSatisfyRobust_deleteEdges_univ x.graph x.b)
    (fun x delE ↦ canSatisfyRobustBool_eq_true_iff x.graph delE x.b)
    computableInPolyTime_canSatisfyRobustBool

end XP

end Papers.arxiv_2305_17598
