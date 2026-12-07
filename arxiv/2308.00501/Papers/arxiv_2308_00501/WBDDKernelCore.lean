module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.FeedbackEdgeStruct
public import Papers.arxiv_2308_00501.GraphPrimitives

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Shared Polytime Kernel Primitives (`WBDDKernelCore`)

Polynomial-time building blocks shared by the feedback-edge-number kernels for \textsc{WBDD}
(Proposition 21), \textsc{BDD} (Proposition 23), and \textsc{BFVD} (Proposition 25, Theorem 15) in
Section 6 of `arXiv:2308.00501`:
- Generic finite-support lookup polytime lemma (`computableInPolyTime_of_eq_const_ge`) and encoding
  length bounds.
- Deterministic polynomial-time inner-degree-2 path finders (`findDeg2Path11`, `findDeg2Path5`) with
  exact soundness and completeness relative to `IsInnerDegTwoPath`.
- Canonical vertex relabeling (`relabelGraph`) producing `0..n-1` vertices and deduplicated
  `i < j` edges of exact cardinality `G.induced.edgeFinset.card`.
- Constant-time base-3 lookup wrapper `shortenPath9` for `shortenPathCaps` on 9 inner capacities.

## Main definitions

* `Papers.«arxiv-2308.00501».vertDeg`
* `Papers.«arxiv-2308.00501».deg2Next`, `isValidDeg2Path`, `findDeg2Path11`, `findDeg2Path5`
* `Papers.«arxiv-2308.00501».relabelGraph`
* `Papers.«arxiv-2308.00501».shortenPath9`

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_of_eq_const_ge`
* `Papers.«arxiv-2308.00501».isValidDeg2Path_sound`, `findDeg2Path11_none_no_path`,
  `findDeg2Path5_none_no_path`
* `Papers.«arxiv-2308.00501».relabelGraphInducedIso`, `relabelGraph_edges_length`,
  `computableInPolyTime_relabelGraph`
* `Papers.«arxiv-2308.00501».shortenPath9_spec`, `computableInPolyTime_shortenPath9`
* `Papers.«arxiv-2308.00501».rule2_wbdd_low_weight_all`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding length bounds and finite-support polytime lookup -/

private theorem ofFunEq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun x => congrArg encB (h x)

/-- Any function `ℕ → β` that equals `default` for all `n ≥ N` is computable in polynomial time
from `encNat` (by finite case splitting on `0, ..., N - 1`). -/
theorem computableInPolyTime_of_eq_const_ge {β : Type} [Inhabited β] {encB : β ↪ List Bool}
    (N : ℕ) (f : ℕ → β) (hconst : ∀ n, N ≤ n → f n = default) :
    ComputableInPolyTime f encNat encB := by
  induction N generalizing f with
  | zero =>
    exact ofFunEq (ComputableInPolyTime.const default) fun n => hconst n (Nat.zero_le n)
  | succ m ih =>
    let g : ℕ → β := fun n => if n = m then default else f n
    have hg : ComputableInPolyTime g encNat encB :=
      ih g fun n hn => by
        dsimp only [g]
        by_cases hnm : n = m
        · simp [hnm]
        · simp only [hnm, ↓reduceIte]; exact hconst n (by omega)
    have htest : ComputableInPolyTime (fun n : ℕ => decide (n = m)) encNat encBool := by fun_prop
    exact ofFunEq (ComputableInPolyTime.ite htest (ComputableInPolyTime.const (f m)) hg) fun n => by
      by_cases hnm : n = m
      · simp [hnm]
      · simp [g, hnm]

/-- Monotonicity of binary encoding length `encNat`. -/
theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-- Binary encoding length grows by at most 1 under successor. -/
theorem length_encNat_succ_le (n : ℕ) : (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 1 ≤ 2 ^ n.size := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ]
  omega

/-- Binary encoding length of `n` is at most `n`. -/
theorem length_encNat_le_self' (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- Any element of a framed list has encoded length at most that of the list. -/
theorem length_encList_mem_le {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | htl
    · omega
    · have := ih htl; omega

/-- Uniform encoded-length bound for a framed list whose elements have length at most `M`. -/
theorem length_encList_bound {α : Type*} (enc : α ↪ List Bool) {l : List α} {M : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-! ### Graph isomorphism invariance, vertex degree, and simultaneous Rule 2 -/

/-- Graph isomorphisms preserving vertex weights preserve `HasWBDDSolution`. -/
theorem hasWBDDSolution_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r k : ℕ} {wG : V → ℕ} {wH : W → ℕ} (hw : ∀ v : V, wH (e v) = wG v) :
    HasWBDDSolution G r k wG ↔ HasWBDDSolution H r k wH := by
  classical
  rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
  constructor
  · rintro ⟨S, hS⟩
    rw [isWBDDSolution_iff] at hS
    let S' : Finset W := S.map e.toEquiv.toEmbedding
    refine ⟨S', isWBDDSolution_iff.mpr ⟨by simpa [S'] using hS.1, fun u hu => ?_⟩⟩
    have hv : e.symm u ∉ S := fun h => hu (Finset.mem_map.mpr ⟨e.symm u, h, by simp⟩)
    have hle := hS.2 (e.symm u) hv
    have hbij : Set.BijOn e (G.neighborSet (e.symm u) \ (S : Set V))
        (H.neighborSet u \ (S' : Set W)) := by
      refine ⟨fun x ⟨hxadj, hxS⟩ => ⟨by simpa using (e.map_rel_iff.mpr hxadj), fun hxS' => by
          obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp hxS'
          exact hxS ((e.injective hyEq) ▸ hy)⟩,
        fun _ _ _ _ h => e.injective h, fun y ⟨hyadj, hyS'⟩ => ⟨e.symm y,
          ⟨e.symm.map_rel_iff.mpr hyadj, fun h =>
            hyS' (Finset.mem_map.mpr ⟨e.symm y, h, by simp⟩)⟩,
          e.apply_symm_apply y⟩⟩
    rw [← hbij.image_eq, hbij.injOn.encard_image]
    have hwu : wH u = wG (e.symm u) := by simpa using hw (e.symm u)
    rw [hwu]; exact hle
  · rintro ⟨S', hS'⟩
    rw [isWBDDSolution_iff] at hS'
    let S : Finset V := S'.map e.symm.toEquiv.toEmbedding
    refine ⟨S, isWBDDSolution_iff.mpr ⟨by simpa [S] using hS'.1, fun v hv => ?_⟩⟩
    have hu : e v ∉ S' := fun h => hv (Finset.mem_map.mpr ⟨e v, h, by simp⟩)
    have hle := hS'.2 (e v) hu
    have hbij : Set.BijOn e.symm (H.neighborSet (e v) \ (S' : Set W))
        (G.neighborSet v \ (S : Set V)) := by
      refine ⟨fun y ⟨hyadj, hyS'⟩ => ⟨by simpa using (e.symm.map_rel_iff.mpr hyadj), fun hyS => by
          obtain ⟨z, hz, hzEq⟩ := Finset.mem_map.mp hyS
          exact hyS' ((e.symm.injective hzEq) ▸ hz)⟩,
        fun _ _ _ _ h => e.symm.injective h, fun x ⟨hxadj, hxS⟩ => ⟨e x,
          ⟨e.map_rel_iff.mpr hxadj, fun h => hxS (Finset.mem_map.mpr ⟨e x, h, by simp⟩)⟩,
          e.symm_apply_apply x⟩⟩
    rw [← hbij.image_eq, hbij.injOn.encard_image, ← hw v]
    exact hle

/-- **Batch Rule 2 (`rr:wbdd_low_weight_rule`)**: simultaneously raising every vertex weight with
`deg(v) + w v < r` to `r - deg(v)` preserves every \textsc{WBDD} solution identically. -/
theorem rule2_wbdd_low_weight_all {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r k : ℕ} {w : V → ℕ} (S : Finset V) :
    IsWBDDSolution G r k w S ↔
      IsWBDDSolution G r k (fun v => if G.degree v + w v < r then r - G.degree v else w v) S := by
  classical
  rw [isWBDDSolution_iff_finset, isWBDDSolution_iff_finset]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  have hsub : (Finset.univ.filter (fun x : V => G.Adj v x ∧ x ∉ S)).card ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hx ⊢
    exact hx.1
  split_ifs with hlt
  · exact ⟨fun _ => by omega, fun _ => by omega⟩
  · rfl

/-- Executable degree of vertex `v` in `G.vertices`. -/
def vertDeg (G : Graph) (v : ℕ) : ℕ :=
  G.vertices.countP (G.adjBool v)

theorem vertDeg_eq (G : Graph) (v : ℕ) : vertDeg G v = G.vertices.countP (G.adjBool v) := by rfl

/-- When `G.vertices.Nodup`, `vertDeg G v` equals the graph degree in `G.induced`. -/
theorem vertDeg_eq_degree {G : Graph} (hnd : G.vertices.Nodup) {v : ℕ} (hv : v ∈ G.vertices) :
    vertDeg G v = G.induced.degree ⟨v, hv⟩ := by
  classical
  have h1 : vertDeg G v = (G.vertices.filter (G.adjBool v)).toFinset.card := by
    rw [vertDeg_eq, List.countP_eq_length_filter, List.toFinset_card_of_nodup (hnd.filter _)]
  rw [h1, ← G.induced.card_neighborFinset_eq_degree]
  have himg : (G.induced.neighborFinset ⟨v, hv⟩).image Subtype.val =
      (G.vertices.filter (G.adjBool v)).toFinset := by
    ext u
    simp only [Finset.mem_image, mem_neighborFinset, Graph.induced_adj, List.mem_toFinset,
      List.mem_filter, Graph.adjBool_eq_true_iff]
    exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ ⟨x.2, hx⟩, fun ⟨hu, hadj⟩ => ⟨⟨u, hu⟩, hadj, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- `vertDeg` is computable in polynomial time (output in unary). -/
theorem computableInPolyTime_vertDeg :
    ComputableInPolyTime (fun p : Graph × ℕ => vertDeg p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  unfold vertDeg
  refine countPWithInput (encGraph_vertices_polyTime (fst encGraph encNat)) ?_
  exact Graph.computableInPolyTime_adjBool.comp
    ((((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
      ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))).prod
      (snd (encPair encGraph encNat) encNat))

/-! ### Polynomial-time inner-degree-2 path finder (lengths 5 and 11) -/

/-- Deterministic step along a degree-2 vertex: given `prev` and `cur`, returns the other neighbor
of `cur` among `G.vertices` (defaulting to `0` if none). -/
def deg2Next (G : Graph) (prev cur : ℕ) : ℕ :=
  let nbrs := G.vertices.filter (G.adjBool cur)
  if nbrs.getD 0 0 = prev then nbrs.getD 1 0 else nbrs.getD 0 0

/-- Trace a candidate 11-vertex inner-degree-2 path starting from directed edge `(v₀, v₁)`. -/
def tracePath11 (G : Graph) (v₀ v₁ : ℕ) : List ℕ :=
  let v₂ := deg2Next G v₀ v₁
  let v₃ := deg2Next G v₁ v₂
  let v₄ := deg2Next G v₂ v₃
  let v₅ := deg2Next G v₃ v₄
  let v₆ := deg2Next G v₄ v₅
  let v₇ := deg2Next G v₅ v₆
  let v₈ := deg2Next G v₆ v₇
  let v₉ := deg2Next G v₇ v₈
  let v₁₀ := deg2Next G v₈ v₉
  [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀]

/-- Trace a candidate 5-vertex inner-degree-2 path starting from directed edge `(v₀, v₁)`. -/
def tracePath5 (G : Graph) (v₀ v₁ : ℕ) : List ℕ :=
  let v₂ := deg2Next G v₀ v₁
  let v₃ := deg2Next G v₁ v₂
  let v₄ := deg2Next G v₂ v₃
  [v₀, v₁, v₂, v₃, v₄]

/-- Executable verifier that `L` is an inner-degree-2 path of length `len` in `G`. -/
def isValidDeg2Path (G : Graph) (L : List ℕ) (len : ℕ) : Bool :=
  (L.length == len) &&
  L.all (fun v => G.vertices.any (fun u => decide (u = v))) &&
  (List.range len).all (fun i =>
    (List.range len).all (fun j => decide (i = j) || decide (L.getD i 0 ≠ L.getD j 0))) &&
  (List.range (len - 1)).all (fun i => G.adjBool (L.getD i 0) (L.getD (i + 1) 0)) &&
  (List.range (len - 2)).all (fun i => decide (vertDeg G (L.getD (i + 1) 0) = 2))

/-- Polynomial-time finder for an 11-vertex inner-degree-2 path in `G`. -/
def findDeg2Path11 (G : Graph) : Option (List ℕ) :=
  (G.vertices.flatMap fun v₁ =>
    let nbrs := G.vertices.filter (G.adjBool v₁)
    if nbrs.length == 2 then
      let c1 := tracePath11 G (nbrs.getD 0 0) v₁
      let c2 := tracePath11 G (nbrs.getD 1 0) v₁
      (if isValidDeg2Path G c1 11 then [c1] else []) ++
      (if isValidDeg2Path G c2 11 then [c2] else [])
    else []).head?

/-- Polynomial-time finder for a 5-vertex inner-degree-2 path in `G`. -/
def findDeg2Path5 (G : Graph) : Option (List ℕ) :=
  (G.vertices.flatMap fun v₁ =>
    let nbrs := G.vertices.filter (G.adjBool v₁)
    if nbrs.length == 2 then
      let c1 := tracePath5 G (nbrs.getD 0 0) v₁
      let c2 := tracePath5 G (nbrs.getD 1 0) v₁
      (if isValidDeg2Path G c1 5 then [c1] else []) ++
      (if isValidDeg2Path G c2 5 then [c2] else [])
    else []).head?

/-- Soundness of `isValidDeg2Path`: any accepted list `L` of length `len ≥ 5` yields an
`IsInnerDegTwoPath G.induced len p` with `(p i).1 = L.getD i.1 0`. -/
theorem isValidDeg2Path_sound {G : Graph} (hnd : G.vertices.Nodup) {L : List ℕ} {len : ℕ}
    (h5 : 5 ≤ len) (hv : isValidDeg2Path G L len = true) :
    ∃ p : Fin len ↪ { v // v ∈ G.vertices },
      (∀ i : Fin len, (p i).1 = L.getD i.1 0) ∧ IsInnerDegTwoPath G.induced len p := by
  classical
  simp only [isValidDeg2Path, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.or_eq_true] at hv
  obtain ⟨⟨⟨⟨hlen, hmem⟩, hdist⟩, hadj⟩, hdeg2⟩ := hv
  have hmem_idx : ∀ i : Fin len, L.getD i.1 0 ∈ G.vertices := fun i => by
    have hlt : i.1 < L.length := by omega
    have hm : L.getD i.1 0 ∈ L := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨u, hu, huv⟩ := hmem _ hm
    exact huv ▸ hu
  let p : Fin len ↪ { v // v ∈ G.vertices } :=
    ⟨fun i => ⟨L.getD i.1 0, hmem_idx i⟩, fun i j hij => by
      by_contra hne
      have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases hdist i.1 i.2 j.1 j.2 with h | h
      · exact hne_val h
      · exact h (congrArg Subtype.val hij)⟩
  refine ⟨p, fun _ => rfl, isInnerDegTwoPath_iff.mpr ⟨h5, fun i hi => ?_, fun i h0 h1 => ?_⟩⟩
  · have h := hadj i.1 (by omega)
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff]
    exact h
  · have hd := hdeg2 (i.1 - 1) (by omega)
    have hidx : i.1 - 1 + 1 = i.1 := by omega
    rw [hidx] at hd
    have hdeg_eq : G.induced.degree (p i) = 2 := by
      rw [← vertDeg_eq_degree hnd (p i).2]; exact hd
    have ha1 : G.induced.Adj (p i) (p ⟨i.1 - 1, by omega⟩) := by
      have h := hadj (i.1 - 1) (by omega)
      rw [hidx] at h
      exact (Graph.adjBool_eq_true_iff G _ _).mp h |>.symm
    have ha2 : G.induced.Adj (p i) (p ⟨i.1 + 1, h1⟩) := by
      have h := hadj i.1 (by omega)
      exact (Graph.adjBool_eq_true_iff G _ _).mp h
    have hne : p ⟨i.1 - 1, by omega⟩ ≠ p ⟨i.1 + 1, h1⟩ := fun h => by
      have := congrArg Fin.val (p.injective h); dsimp only at this; omega
    have hsub : ({p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, h1⟩} : Finset _) ⊆
        G.induced.neighborFinset (p i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ha1
      · exact ha2
    have hcard : ({p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, h1⟩} : Finset _).card =
        (G.induced.neighborFinset (p i)).card := by
      rw [Finset.card_pair hne, G.induced.card_neighborFinset_eq_degree, hdeg_eq]
    have hfeq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext x
    change G.induced.Adj (p i) x ↔ _
    rw [← mem_neighborFinset, ← hfeq]
    simp

private lemma deg2Next_eq_of_nbrs {G : Graph} (hnd : G.vertices.Nodup)
    {prev cur nxt : { v // v ∈ G.vertices }} (hne : prev ≠ nxt)
    (hnbr : G.induced.neighborSet cur = {prev, nxt}) :
    deg2Next G prev.1 cur.1 = nxt.1 := by
  classical
  have hsub : (G.vertices.filter (G.adjBool cur.1)).toFinset = {prev.1, nxt.1} := by
    ext u
    simp only [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hadj⟩
      have hmem : (⟨u, hu⟩ : { v // v ∈ G.vertices }) ∈ G.induced.neighborSet cur := hadj
      rw [hnbr] at hmem
      rcases hmem with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (rfl | rfl)
      · exact ⟨prev.2, by
          have : prev ∈ G.induced.neighborSet cur := by rw [hnbr]; simp
          exact this⟩
      · exact ⟨nxt.2, by
          have : nxt ∈ G.induced.neighborSet cur := by rw [hnbr]; simp
          exact this⟩
  have hne_val : prev.1 ≠ nxt.1 := fun h => hne (Subtype.ext h)
  have hndf : (G.vertices.filter (G.adjBool cur.1)).Nodup := hnd.filter _
  have hlen : (G.vertices.filter (G.adjBool cur.1)).length = 2 := by
    rw [← List.toFinset_card_of_nodup hndf, hsub, Finset.card_pair hne_val]
  rcases hl : G.vertices.filter (G.adjBool cur.1) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hlen; simp at hlen
  · rw [hl] at hsub hndf
    have hab : a ≠ b := (List.nodup_cons.mp hndf).1 |> fun h heq => h (heq ▸ List.mem_cons_self ..)
    have hpair : ({a, b} : Finset ℕ) = {prev.1, nxt.1} := by simpa using hsub
    have ha_mem : a ∈ ({prev.1, nxt.1} : Finset ℕ) := hpair ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ ({prev.1, nxt.1} : Finset ℕ) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    unfold deg2Next
    rw [hl]
    rcases ha_mem with rfl | rfl
    · rcases hb_mem with hba | rfl
      · exact (hab hba.symm).elim
      · simp
    · simp [hne_val.symm]
  · rw [hl] at hlen; simp at hlen

private lemma isValidDeg2Path_of_isInnerDegTwoPath {G : Graph} (hnd : G.vertices.Nodup) {len : ℕ}
    {p : Fin len ↪ { v // v ∈ G.vertices }} (hp : IsInnerDegTwoPath G.induced len p) :
    isValidDeg2Path G ((List.finRange len).map fun i => (p i).1) len = true := by
  obtain ⟨h5, hadj, hnbr⟩ := isInnerDegTwoPath_iff.mp hp
  set L := (List.finRange len).map fun i => (p i).1
  have hget : ∀ i (hi : i < len), L.getD i 0 = (p ⟨i, hi⟩).1 := fun i hi => by
    have hlt : i < L.length := by simp [L, hi]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [L]
  simp only [isValidDeg2Path, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.or_eq_true]
  refine ⟨⟨⟨⟨by simp [L], fun v hv => ?_⟩, fun i hi j hj => ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨(p k).1, (p k).2, rfl⟩
  · by_cases hij : i = j
    · exact Or.inl hij
    · right
      rw [hget i hi, hget j hj]
      intro heq
      have := congrArg Fin.val (p.injective (Subtype.ext heq))
      exact hij this
  · rw [hget i (by omega), hget (i + 1) (by omega), Graph.adjBool_eq_true_iff]
    exact hadj ⟨i, by omega⟩ (by dsimp only; omega)
  · rw [hget (i + 1) (by omega), vertDeg_eq_degree hnd (p ⟨i + 1, by omega⟩).2]
    classical
    rw [← G.induced.card_neighborFinset_eq_degree]
    have hns := hnbr ⟨i + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    have hne : p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val (p.injective h); dsimp only at this; omega
    have hfeq : G.induced.neighborFinset (p ⟨i + 1, by omega⟩) =
        {p ⟨i, by omega⟩, p ⟨i + 2, by omega⟩} := by
      ext x
      rw [mem_neighborFinset]
      change x ∈ G.induced.neighborSet (p ⟨i + 1, by omega⟩) ↔ _
      rw [hns]
      simp [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
    rw [hfeq, Finset.card_pair hne]

/-- Soundness of `findDeg2Path11`. -/
theorem findDeg2Path11_some_valid {G : Graph} {L : List ℕ} (h : findDeg2Path11 G = some L) :
    isValidDeg2Path G L 11 = true := by
  have hmem : L ∈ G.vertices.flatMap (fun v₁ =>
      let nbrs := G.vertices.filter (G.adjBool v₁)
      if nbrs.length == 2 then
        let c1 := tracePath11 G (nbrs.getD 0 0) v₁
        let c2 := tracePath11 G (nbrs.getD 1 0) v₁
        (if isValidDeg2Path G c1 11 then [c1] else []) ++
        (if isValidDeg2Path G c2 11 then [c2] else [])
      else []) := List.mem_of_head? h
  obtain ⟨v₁, _, hv₁⟩ := List.mem_flatMap.mp hmem
  dsimp only at hv₁
  by_cases hlen : (G.vertices.filter (G.adjBool v₁)).length == 2
  · simp only [hlen, ↓reduceIte, List.mem_append] at hv₁
    rcases hv₁ with h1 | h2
    · by_cases hv : isValidDeg2Path G (tracePath11 G
          ((G.vertices.filter (G.adjBool v₁)).getD 0 0) v₁) 11 = true
      · simp only [hv, ↓reduceIte, List.mem_singleton] at h1; exact h1 ▸ hv
      · simp only [hv] at h1; cases h1
    · by_cases hv : isValidDeg2Path G (tracePath11 G
          ((G.vertices.filter (G.adjBool v₁)).getD 1 0) v₁) 11 = true
      · simp only [hv, ↓reduceIte, List.mem_singleton] at h2; exact h2 ▸ hv
      · simp only [hv] at h2; cases h2
  · simp only [hlen] at hv₁; cases hv₁

/-- Completeness of `findDeg2Path11`: if it returns `none`, `G.induced` has no 11-vertex
inner-degree-2 path. -/
theorem findDeg2Path11_none_no_path {G : Graph} (hnd : G.vertices.Nodup)
    (h : findDeg2Path11 G = none) :
    ∀ p : Fin 11 ↪ { v // v ∈ G.vertices }, ¬ IsInnerDegTwoPath G.induced 11 p := by
  intro p hp
  obtain ⟨_, _, hnbr⟩ := isInnerDegTwoPath_iff.mp hp
  set v₁ := (p ⟨1, by omega⟩).1
  have hv₁ : v₁ ∈ G.vertices := (p ⟨1, by omega⟩).2
  have hnbr1 := hnbr ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hne02 : p ⟨0, by omega⟩ ≠ p ⟨2, by omega⟩ := fun heq => by
    have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
  have hndf : (G.vertices.filter (G.adjBool v₁)).Nodup := hnd.filter _
  have hsub : (G.vertices.filter (G.adjBool v₁)).toFinset =
      {(p ⟨0, by omega⟩).1, (p ⟨2, by omega⟩).1} := by
    classical
    ext u
    simp only [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hadj⟩
      have hm : (⟨u, hu⟩ : { v // v ∈ G.vertices }) ∈ G.induced.neighborSet (p ⟨1, by omega⟩) :=
        hadj
      rw [hnbr1] at hm
      rcases hm with h' | h'
      · exact Or.inl (congrArg Subtype.val h')
      · exact Or.inr (congrArg Subtype.val h')
    · rintro (rfl | rfl)
      · exact ⟨(p ⟨0, by omega⟩).2, by
          have : p ⟨0, by omega⟩ ∈ G.induced.neighborSet (p ⟨1, by omega⟩) := by rw [hnbr1]; simp
          exact this⟩
      · exact ⟨(p ⟨2, by omega⟩).2, by
          have : p ⟨2, by omega⟩ ∈ G.induced.neighborSet (p ⟨1, by omega⟩) := by rw [hnbr1]; simp
          exact this⟩
  have hlen : (G.vertices.filter (G.adjBool v₁)).length = 2 := by
    rw [← List.toFinset_card_of_nodup hndf, hsub,
      Finset.card_pair (fun heq => hne02 (Subtype.ext heq))]
  have hstep : ∀ (i : ℕ) (hi : i + 2 < 11),
      deg2Next G (p ⟨i, by omega⟩).1 (p ⟨i + 1, by omega⟩).1 = (p ⟨i + 2, hi⟩).1 := fun i hi => by
    apply deg2Next_eq_of_nbrs hnd
    · intro heq; have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
    · simpa [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using
        hnbr ⟨i + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have htrace : tracePath11 G (p ⟨0, by omega⟩).1 v₁ =
      (List.finRange 11).map fun i => (p i).1 := by
    unfold tracePath11
    dsimp only [v₁]
    rw [hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega), hstep 3 (by omega),
      hstep 4 (by omega), hstep 5 (by omega), hstep 6 (by omega), hstep 7 (by omega),
      hstep 8 (by omega)]
    rfl
  have hvalid : isValidDeg2Path G (tracePath11 G (p ⟨0, by omega⟩).1 v₁) 11 = true := by
    rw [htrace]; exact isValidDeg2Path_of_isInnerDegTwoPath hnd hp
  have hp0_mem : (p ⟨0, by omega⟩).1 ∈ G.vertices.filter (G.adjBool v₁) := by
    rw [← List.mem_toFinset, hsub]; simp
  have hget01 : (G.vertices.filter (G.adjBool v₁)).getD 0 0 = (p ⟨0, by omega⟩).1 ∨
      (G.vertices.filter (G.adjBool v₁)).getD 1 0 = (p ⟨0, by omega⟩).1 := by
    rcases hl : G.vertices.filter (G.adjBool v₁) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rw [hl] at hlen; simp at hlen
    · rw [hl] at hlen; simp at hlen
    · rw [hl] at hp0_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0_mem
      rcases hp0_mem with rfl | rfl <;> simp
    · rw [hl] at hlen; simp at hlen
  set cand11 : List (List ℕ) := G.vertices.flatMap fun v₁ =>
    let nbrs := G.vertices.filter (G.adjBool v₁)
    if nbrs.length == 2 then
      let c1 := tracePath11 G (nbrs.getD 0 0) v₁
      let c2 := tracePath11 G (nbrs.getD 1 0) v₁
      (if isValidDeg2Path G c1 11 then [c1] else []) ++
      (if isValidDeg2Path G c2 11 then [c2] else [])
    else []
  have hne_list : cand11 ≠ [] := by
    intro hemp
    have hmem : tracePath11 G (p ⟨0, by omega⟩).1 v₁ ∈ cand11 := by
      refine List.mem_flatMap.mpr ⟨v₁, hv₁, ?_⟩
      simp only [hlen, beq_self_eq_true, ↓reduceIte, List.mem_append]
      rcases hget01 with h0 | h1
      · left; rw [h0, hvalid]; simp
      · right; rw [h1, hvalid]; simp
    rw [hemp] at hmem; cases hmem
  exact hne_list (List.head?_eq_none_iff.mp h)

/-- Soundness of `findDeg2Path5`. -/
theorem findDeg2Path5_some_valid {G : Graph} {L : List ℕ} (h : findDeg2Path5 G = some L) :
    isValidDeg2Path G L 5 = true := by
  have hmem : L ∈ G.vertices.flatMap (fun v₁ =>
      let nbrs := G.vertices.filter (G.adjBool v₁)
      if nbrs.length == 2 then
        let c1 := tracePath5 G (nbrs.getD 0 0) v₁
        let c2 := tracePath5 G (nbrs.getD 1 0) v₁
        (if isValidDeg2Path G c1 5 then [c1] else []) ++
        (if isValidDeg2Path G c2 5 then [c2] else [])
      else []) := List.mem_of_head? h
  obtain ⟨v₁, _, hv₁⟩ := List.mem_flatMap.mp hmem
  dsimp only at hv₁
  by_cases hlen : (G.vertices.filter (G.adjBool v₁)).length == 2
  · simp only [hlen, ↓reduceIte, List.mem_append] at hv₁
    rcases hv₁ with h1 | h2
    · by_cases hv : isValidDeg2Path G (tracePath5 G
          ((G.vertices.filter (G.adjBool v₁)).getD 0 0) v₁) 5 = true
      · simp only [hv, ↓reduceIte, List.mem_singleton] at h1; exact h1 ▸ hv
      · simp only [hv] at h1; cases h1
    · by_cases hv : isValidDeg2Path G (tracePath5 G
          ((G.vertices.filter (G.adjBool v₁)).getD 1 0) v₁) 5 = true
      · simp only [hv, ↓reduceIte, List.mem_singleton] at h2; exact h2 ▸ hv
      · simp only [hv] at h2; cases h2
  · simp only [hlen] at hv₁; cases hv₁

/-- Completeness of `findDeg2Path5`: if it returns `none`, `G.induced` has no 5-vertex
inner-degree-2 path. -/
theorem findDeg2Path5_none_no_path {G : Graph} (hnd : G.vertices.Nodup)
    (h : findDeg2Path5 G = none) :
    ∀ p : Fin 5 ↪ { v // v ∈ G.vertices }, ¬ IsInnerDegTwoPath G.induced 5 p := by
  intro p hp
  obtain ⟨_, _, hnbr⟩ := isInnerDegTwoPath_iff.mp hp
  set v₁ := (p ⟨1, by omega⟩).1
  have hv₁ : v₁ ∈ G.vertices := (p ⟨1, by omega⟩).2
  have hnbr1 := hnbr ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hne02 : p ⟨0, by omega⟩ ≠ p ⟨2, by omega⟩ := fun heq => by
    have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
  have hndf : (G.vertices.filter (G.adjBool v₁)).Nodup := hnd.filter _
  have hsub : (G.vertices.filter (G.adjBool v₁)).toFinset =
      {(p ⟨0, by omega⟩).1, (p ⟨2, by omega⟩).1} := by
    classical
    ext u
    simp only [List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hadj⟩
      have hm : (⟨u, hu⟩ : { v // v ∈ G.vertices }) ∈ G.induced.neighborSet (p ⟨1, by omega⟩) :=
        hadj
      rw [hnbr1] at hm
      rcases hm with h' | h'
      · exact Or.inl (congrArg Subtype.val h')
      · exact Or.inr (congrArg Subtype.val h')
    · rintro (rfl | rfl)
      · exact ⟨(p ⟨0, by omega⟩).2, by
          have : p ⟨0, by omega⟩ ∈ G.induced.neighborSet (p ⟨1, by omega⟩) := by rw [hnbr1]; simp
          exact this⟩
      · exact ⟨(p ⟨2, by omega⟩).2, by
          have : p ⟨2, by omega⟩ ∈ G.induced.neighborSet (p ⟨1, by omega⟩) := by rw [hnbr1]; simp
          exact this⟩
  have hlen : (G.vertices.filter (G.adjBool v₁)).length = 2 := by
    rw [← List.toFinset_card_of_nodup hndf, hsub,
      Finset.card_pair (fun heq => hne02 (Subtype.ext heq))]
  have hstep : ∀ (i : ℕ) (hi : i + 2 < 5),
      deg2Next G (p ⟨i, by omega⟩).1 (p ⟨i + 1, by omega⟩).1 = (p ⟨i + 2, hi⟩).1 := fun i hi => by
    apply deg2Next_eq_of_nbrs hnd
    · intro heq; have := congrArg Fin.val (p.injective heq); dsimp only at this; omega
    · simpa [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using
        hnbr ⟨i + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have htrace : tracePath5 G (p ⟨0, by omega⟩).1 v₁ =
      (List.finRange 5).map fun i => (p i).1 := by
    unfold tracePath5
    dsimp only [v₁]
    rw [hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega)]
    rfl
  have hvalid : isValidDeg2Path G (tracePath5 G (p ⟨0, by omega⟩).1 v₁) 5 = true := by
    rw [htrace]; exact isValidDeg2Path_of_isInnerDegTwoPath hnd hp
  have hp0_mem : (p ⟨0, by omega⟩).1 ∈ G.vertices.filter (G.adjBool v₁) := by
    rw [← List.mem_toFinset, hsub]; simp
  have hget01 : (G.vertices.filter (G.adjBool v₁)).getD 0 0 = (p ⟨0, by omega⟩).1 ∨
      (G.vertices.filter (G.adjBool v₁)).getD 1 0 = (p ⟨0, by omega⟩).1 := by
    rcases hl : G.vertices.filter (G.adjBool v₁) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rw [hl] at hlen; simp at hlen
    · rw [hl] at hlen; simp at hlen
    · rw [hl] at hp0_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp0_mem
      rcases hp0_mem with rfl | rfl <;> simp
    · rw [hl] at hlen; simp at hlen
  set cand5 : List (List ℕ) := G.vertices.flatMap fun v₁ =>
    let nbrs := G.vertices.filter (G.adjBool v₁)
    if nbrs.length == 2 then
      let c1 := tracePath5 G (nbrs.getD 0 0) v₁
      let c2 := tracePath5 G (nbrs.getD 1 0) v₁
      (if isValidDeg2Path G c1 5 then [c1] else []) ++
      (if isValidDeg2Path G c2 5 then [c2] else [])
    else []
  have hne_list : cand5 ≠ [] := by
    intro hemp
    have hmem : tracePath5 G (p ⟨0, by omega⟩).1 v₁ ∈ cand5 := by
      refine List.mem_flatMap.mpr ⟨v₁, hv₁, ?_⟩
      simp only [hlen, beq_self_eq_true, ↓reduceIte, List.mem_append]
      rcases hget01 with h0 | h1
      · left; rw [h0, hvalid]; simp
      · right; rw [h1, hvalid]; simp
    rw [hemp] at hmem; cases hmem
  exact hne_list (List.head?_eq_none_iff.mp h)

/-- `deg2Next` is computable in polynomial time. -/
theorem computableInPolyTime_deg2Next :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => deg2Next p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by
  unfold deg2Next
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)
  have hprev : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    (snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)
  have hcur : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    snd (encPair encGraph encNat) encNat
  have hnbrs : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ => p.1.1.vertices.filter (p.1.1.adjBool p.2))
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    filterWithInput (encGraph_vertices_polyTime hG)
      (Graph.computableInPolyTime_adjBool.comp
        (((hG.comp (fst _ _)).prod (hcur.comp (fst _ _))).prod (snd _ _)))
  have h0 := listGetDWithInput hnbrs (const (encOut := encUnary) 0) 0
  have h1 := listGetDWithInput hnbrs (const (encOut := encUnary) 1) 0
  have hcond : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ =>
        decide ((p.1.1.vertices.filter (p.1.1.adjBool p.2)).getD 0 0 = p.1.2))
      (encPair (encPair encGraph encNat) encNat) encBool :=
    ofFunEq (ComputableInPolyTime.beq h0 hprev) fun _ => Bool.eq_iff_iff.mpr (by simp)
  exact ofFunEq (ComputableInPolyTime.ite hcond h1 h0) fun _ => by simp

private theorem computableInPolyTime_deg2Next_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph} {prev cur : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hprev : ComputableInPolyTime prev enc encNat)
    (hcur : ComputableInPolyTime cur enc encNat) :
    ComputableInPolyTime (fun x => deg2Next (G x) (prev x) (cur x)) enc encNat :=
  ofFunEq (computableInPolyTime_deg2Next.comp ((hG.prod hprev).prod hcur)) fun _ => rfl

private theorem consNat {γ : Type} {enc : γ ↪ List Bool} {a : γ → ℕ} {l : γ → List ℕ}
    (ha : ComputableInPolyTime a enc encNat)
    (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => a x :: l x) enc (encList encNat) :=
  (cons encNat).comp (ha.prod hl)

private theorem computableInPolyTime_tracePath11 :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => tracePath11 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (fst encGraph encNat).comp (fst _ _)
  have hv0 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    (snd encGraph encNat).comp (fst _ _)
  have hv1 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encNat) encNat) encNat := snd _ _
  have hv2 := computableInPolyTime_deg2Next_comp hG hv0 hv1
  have hv3 := computableInPolyTime_deg2Next_comp hG hv1 hv2
  have hv4 := computableInPolyTime_deg2Next_comp hG hv2 hv3
  have hv5 := computableInPolyTime_deg2Next_comp hG hv3 hv4
  have hv6 := computableInPolyTime_deg2Next_comp hG hv4 hv5
  have hv7 := computableInPolyTime_deg2Next_comp hG hv5 hv6
  have hv8 := computableInPolyTime_deg2Next_comp hG hv6 hv7
  have hv9 := computableInPolyTime_deg2Next_comp hG hv7 hv8
  have hv10 := computableInPolyTime_deg2Next_comp hG hv8 hv9
  unfold tracePath11
  dsimp only
  exact consNat hv0 (consNat hv1 (consNat hv2 (consNat hv3 (consNat hv4 (consNat hv5
    (consNat hv6 (consNat hv7 (consNat hv8 (consNat hv9 (consNat hv10 (const [])))))))))))

private theorem computableInPolyTime_tracePath5 :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => tracePath5 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (fst encGraph encNat).comp (fst _ _)
  have hv0 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    (snd encGraph encNat).comp (fst _ _)
  have hv1 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encNat) encNat) encNat := snd _ _
  have hv2 := computableInPolyTime_deg2Next_comp hG hv0 hv1
  have hv3 := computableInPolyTime_deg2Next_comp hG hv1 hv2
  have hv4 := computableInPolyTime_deg2Next_comp hG hv2 hv3
  unfold tracePath5
  dsimp only
  exact consNat hv0 (consNat hv1 (consNat hv2 (consNat hv3 (consNat hv4 (const [])))))

private theorem boolAnd {γ : Type} {enc : γ ↪ List Bool} {a b : γ → Bool}
    (ha : ComputableInPolyTime a enc encBool) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => a x && b x) enc encBool :=
  ofFunEq (ComputableInPolyTime.ite ha hb (const false)) fun x => by cases a x <;> rfl

/-- For any fixed `len : ℕ`, `isValidDeg2Path` is computable in polynomial time. -/
theorem computableInPolyTime_isValidDeg2Path (len : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ => isValidDeg2Path p.1 p.2 len)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isValidDeg2Path
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1)
      (encPair encGraph (encList encNat)) encGraph := fst _ _
  have hL : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd _ _
  have hget : ∀ k : ℕ, ComputableInPolyTime (fun p : Graph × List ℕ => p.2.getD k 0)
      (encPair encGraph (encList encNat)) encNat := fun k =>
    listGetDWithInput hL (const (encOut := encUnary) k) 0
  have h1 : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length == len)
      (encPair encGraph (encList encNat)) encBool :=
    unary_beq ((length_list encNat).comp hL) (const (encOut := encUnary) len)
  have h2 : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.2.all fun v => p.1.vertices.any fun u => decide (u = v))
      (encPair encGraph (encList encNat)) encBool := by
    refine allWithInput hL ?_
    refine anyWithInput (encGraph_vertices_polyTime (hG.comp (fst _ _))) ?_
    exact ofFunEq (ComputableInPolyTime.beq (snd _ _) ((snd _ _).comp (fst _ _))) fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  have h3 : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range len).all fun i =>
          (List.range len).all fun j => decide (i = j) || decide (p.2.getD i 0 ≠ p.2.getD j 0))
      (encPair encGraph (encList encNat)) encBool :=
    allConst (List.range len) fun i _ =>
      allConst (List.range len) fun j _ => by
        by_cases hij : i = j
        · exact ofFunEq (const true) fun _ => by simp [hij]
        · exact ofFunEq (bool_not.comp (ComputableInPolyTime.beq (hget i) (hget j))) fun _ =>
            Bool.eq_iff_iff.mpr (by simp [hij])
  have h4 : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range (len - 1)).all fun i => p.1.adjBool (p.2.getD i 0) (p.2.getD (i + 1) 0))
      (encPair encGraph (encList encNat)) encBool :=
    allConst (List.range (len - 1)) fun i _ =>
      Graph.computableInPolyTime_adjBool.comp ((hG.prod (hget i)).prod (hget (i + 1)))
  have h5 : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range (len - 2)).all fun i => decide (vertDeg p.1 (p.2.getD (i + 1) 0) = 2))
      (encPair encGraph (encList encNat)) encBool :=
    allConst (List.range (len - 2)) fun i _ =>
      ofFunEq (unary_beq (computableInPolyTime_vertDeg.comp (hG.prod (hget (i + 1))))
        (const (encOut := encUnary) 2)) fun _ => Bool.eq_iff_iff.mpr (by simp)
  exact boolAnd (boolAnd (boolAnd (boolAnd h1 h2) h3) h4) h5

private theorem computableInPolyTime_findDeg2Path_aux (len : ℕ)
    (trace : Graph → ℕ → ℕ → List ℕ)
    (htrace : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => trace p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat)) :
    ComputableInPolyTime
      (fun G : Graph =>
        (G.vertices.flatMap fun v₁ =>
          let nbrs := G.vertices.filter (G.adjBool v₁)
          if nbrs.length == 2 then
            let c1 := trace G (nbrs.getD 0 0) v₁
            let c2 := trace G (nbrs.getD 1 0) v₁
            (if isValidDeg2Path G c1 len then [c1] else []) ++
            (if isValidDeg2Path G c2 len then [c2] else [])
          else []).head?)
      encGraph (encOption (encList encNat)) := by
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) (encPair encGraph encNat) encGraph :=
    fst _ _
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.2) (encPair encGraph encNat) encNat :=
    snd _ _
  have hnbrs : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices.filter (p.1.adjBool p.2))
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (encGraph_vertices_polyTime hG)
      (Graph.computableInPolyTime_adjBool.comp
        (((hG.comp (fst _ _)).prod (hv.comp (fst _ _))).prod (snd _ _)))
  have hlen : ComputableInPolyTime
      (fun p : Graph × ℕ => (p.1.vertices.filter (p.1.adjBool p.2)).length == 2)
      (encPair encGraph encNat) encBool :=
    unary_beq ((length_list encNat).comp hnbrs) (const (encOut := encUnary) 2)
  have hn0 := listGetDWithInput hnbrs (const (encOut := encUnary) 0) 0
  have hn1 := listGetDWithInput hnbrs (const (encOut := encUnary) 1) 0
  have hc1 := htrace.comp ((hG.prod hn0).prod hv)
  have hc2 := htrace.comp ((hG.prod hn1).prod hv)
  have hv1 := (computableInPolyTime_isValidDeg2Path len).comp (hG.prod hc1)
  have hv2 := (computableInPolyTime_isValidDeg2Path len).comp (hG.prod hc2)
  have hb1 := ComputableInPolyTime.ite hv1
    ((cons (encList encNat)).comp (hc1.prod (const []))) (const [])
  have hb2 := ComputableInPolyTime.ite hv2
    ((cons (encList encNat)).comp (hc2.prod (const []))) (const [])
  have hbody := ComputableInPolyTime.ite hlen
    ((listAppend (encList encNat)).comp (hb1.prod hb2)) (const [])
  exact (head? (encList encNat)).comp (flatMapWithInput (encGraph_vertices_polyTime id') hbody)

/-- `findDeg2Path11` is computable in polynomial time. -/
theorem computableInPolyTime_findDeg2Path11 :
    ComputableInPolyTime findDeg2Path11 encGraph (encOption (encList encNat)) :=
  computableInPolyTime_findDeg2Path_aux 11 tracePath11 computableInPolyTime_tracePath11

/-- `findDeg2Path5` is computable in polynomial time. -/
theorem computableInPolyTime_findDeg2Path5 :
    ComputableInPolyTime findDeg2Path5 encGraph (encOption (encList encNat)) :=
  computableInPolyTime_findDeg2Path_aux 5 tracePath5 computableInPolyTime_tracePath5

/-! ### Canonical vertex relabeling (`relabelGraph`) -/

/-- Relabel a graph `G` (assumed `G.vertices.Nodup`) onto canonical vertices `0, 1, ..., n - 1`
with deduplicated canonical edges `(i, j)` (`i < j`). -/
def relabelGraph (G : Graph) : Graph :=
  let n := G.vertices.length
  let verts := List.range n
  let edges := verts.flatMap fun i =>
    (verts.filter fun j =>
      decide (i < j) && G.adjBool (G.vertices.getD i 0) (G.vertices.getD j 0)).map fun j => (i, j)
  ⟨verts, edges⟩

/-- Vertex list of `relabelGraph G` is `List.range G.vertices.length`. -/
theorem relabelGraph_vertices (G : Graph) :
    (relabelGraph G).vertices = List.range G.vertices.length := by
  rfl

/-- `(relabelGraph G).vertices` has no duplicates. -/
theorem relabelGraph_nodup (G : Graph) : (relabelGraph G).vertices.Nodup :=
  List.nodup_range

/-- Membership in `(relabelGraph G).edges`. -/
theorem mem_relabelGraph_edges {G : Graph} {i j : ℕ} :
    (i, j) ∈ (relabelGraph G).edges ↔
      i < G.vertices.length ∧ j < G.vertices.length ∧ i < j ∧
        G.adjBool (G.vertices.getD i 0) (G.vertices.getD j 0) = true := by
  simp only [relabelGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

/-- When `G.vertices.Nodup`, `(relabelGraph G).induced` is isomorphic to `G.induced`. -/
def relabelGraphInducedIso {G : Graph} (hnd : G.vertices.Nodup) :
    (relabelGraph G).induced ≃g G.induced where
  toFun x :=
    have hx : x.1 < G.vertices.length := List.mem_range.mp x.2
    ⟨G.vertices.getD x.1 0, by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx⟩
  invFun y :=
    ⟨G.vertices.idxOf y.1, List.mem_range.mpr (List.idxOf_lt_length_iff.mpr y.2)⟩
  left_inv x := by
    have hx : x.1 < G.vertices.length := List.mem_range.mp x.2
    apply Subtype.ext
    dsimp only
    rw [List.getD_eq_getElem _ _ hx]
    exact hnd.idxOf_getElem x.1 hx
  right_inv y := by
    have hlt : G.vertices.idxOf y.1 < G.vertices.length := List.idxOf_lt_length_iff.mpr y.2
    apply Subtype.ext
    dsimp only
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  map_rel_iff' {x y} := by
    have hx : x.1 < G.vertices.length := List.mem_range.mp x.2
    have hy : y.1 < G.vertices.length := List.mem_range.mp y.2
    change G.toSimpleGraph.Adj (G.vertices.getD x.1 0) (G.vertices.getD y.1 0) ↔
      (relabelGraph G).toSimpleGraph.Adj x.1 y.1
    rw [← Graph.adjBool_eq_true_iff, Graph.toSimpleGraph_adj]
    constructor
    · intro hadj
      have hne : x.1 ≠ y.1 := fun h => by
        have h' : G.vertices.getD x.1 0 = G.vertices.getD y.1 0 :=
          congrArg (fun k => G.vertices.getD k 0) h
        have hadj' := (Graph.adjBool_eq_true_iff G _ _).mp hadj
        exact G.toSimpleGraph.loopless.irrefl _ (h' ▸ hadj')
      refine ⟨hne, ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; exact mem_relabelGraph_edges.mpr ⟨hx, hy, hlt, hadj⟩
      · right
        have hsym : G.adjBool (G.vertices.getD y.1 0) (G.vertices.getD x.1 0) = true := by
          rw [Graph.adjBool_eq_true_iff] at hadj ⊢; exact hadj.symm
        exact mem_relabelGraph_edges.mpr ⟨hy, hx, hgt, hsym⟩
    · rintro ⟨_, h1 | h2⟩
      · exact (mem_relabelGraph_edges.mp h1).2.2.2
      · have hsym := (mem_relabelGraph_edges.mp h2).2.2.2
        rw [Graph.adjBool_eq_true_iff] at hsym ⊢; exact hsym.symm

/-- `relabelGraph` preserves `graphFEN` when `G.vertices.Nodup`. -/
theorem relabelGraph_graphFEN_eq {G : Graph} (hnd : G.vertices.Nodup) :
    graphFEN (relabelGraph G) = graphFEN G := by
  rw [graphFEN_eq, graphFEN_eq]
  exact SimpleGraph.Iso.fesNum_eq (relabelGraphInducedIso hnd)

/-- `(relabelGraph G).edges` has exact length `G.induced.edgeFinset.card` when
`G.vertices.Nodup`. -/
theorem relabelGraph_edges_length {G : Graph} (hnd : G.vertices.Nodup) :
    (relabelGraph G).edges.length = G.induced.edgeFinset.card := by
  classical
  have hnd_e : (relabelGraph G).edges.Nodup := by
    unfold relabelGraph
    dsimp only
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2, ?_⟩
    exact List.nodup_range.imp_of_mem fun {i j} _ _ hij =>
      List.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨_, _, h2⟩ := List.mem_map.mp hx2
        exact hij (Prod.mk.inj h2).1.symm
  rw [← List.toFinset_card_of_nodup hnd_e]
  refine Finset.card_bij
    (fun e he =>
      have hm := mem_relabelGraph_edges.mp (List.mem_toFinset.mp he)
      s(⟨G.vertices.getD e.1 0,
            by rw [List.getD_eq_getElem _ _ hm.1]; exact List.getElem_mem hm.1⟩,
        ⟨G.vertices.getD e.2 0,
            by rw [List.getD_eq_getElem _ _ hm.2.1]; exact List.getElem_mem hm.2.1⟩))
    (fun e he => by
      have hm := mem_relabelGraph_edges.mp (List.mem_toFinset.mp he)
      rw [mem_edgeFinset]
      exact (Graph.adjBool_eq_true_iff G _ _).mp hm.2.2.2)
    (fun e1 he1 e2 he2 heq => by
      have hm1 := mem_relabelGraph_edges.mp (List.mem_toFinset.mp he1)
      have hm2 := mem_relabelGraph_edges.mp (List.mem_toFinset.mp he2)
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hva : G.vertices.getD e1.1 0 = G.vertices.getD e2.1 0 := congrArg Subtype.val ha
        have hvb : G.vertices.getD e1.2 0 = G.vertices.getD e2.2 0 := congrArg Subtype.val hb
        rw [List.getD_eq_getElem _ _ hm1.1, List.getD_eq_getElem _ _ hm2.1] at hva
        rw [List.getD_eq_getElem _ _ hm1.2.1, List.getD_eq_getElem _ _ hm2.2.1] at hvb
        exact Prod.ext (hnd.getElem_inj_iff.mp hva) (hnd.getElem_inj_iff.mp hvb)
      · have hva : G.vertices.getD e1.1 0 = G.vertices.getD e2.2 0 := congrArg Subtype.val ha
        have hvb : G.vertices.getD e1.2 0 = G.vertices.getD e2.1 0 := congrArg Subtype.val hb
        rw [List.getD_eq_getElem _ _ hm1.1, List.getD_eq_getElem _ _ hm2.2.1] at hva
        rw [List.getD_eq_getElem _ _ hm1.2.1, List.getD_eq_getElem _ _ hm2.1] at hvb
        have h1 := hnd.getElem_inj_iff.mp hva
        have h2 := hnd.getElem_inj_iff.mp hvb
        omega)
    (fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.induced.Adj u v := mem_edgeFinset.mp he
        set i := G.vertices.idxOf u.1
        set j := G.vertices.idxOf v.1
        have hi : i < G.vertices.length := List.idxOf_lt_length_iff.mpr u.2
        have hj : j < G.vertices.length := List.idxOf_lt_length_iff.mpr v.2
        have hgu : G.vertices.getD i 0 = u.1 := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_idxOf hi
        have hgv : G.vertices.getD j 0 = v.1 := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_idxOf hj
        have hne : i ≠ j := fun h => hadj.ne (Subtype.ext (by rw [← hgu, ← hgv, h]))
        rcases Nat.lt_or_gt_of_ne hne with hij | hji
        · refine ⟨(i, j), List.mem_toFinset.mpr (mem_relabelGraph_edges.mpr
            ⟨hi, hj, hij, (Graph.adjBool_eq_true_iff G _ _).mpr (by rwa [hgu, hgv])⟩), ?_⟩
          exact congrArg₂ (fun a b => s(a, b)) (Subtype.ext hgu) (Subtype.ext hgv)
        · refine ⟨(j, i), List.mem_toFinset.mpr (mem_relabelGraph_edges.mpr
            ⟨hj, hi, hji, (Graph.adjBool_eq_true_iff G _ _).mpr
              (by rw [hgu, hgv]; exact hadj.symm)⟩), ?_⟩
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun a b => s(a, b)) (Subtype.ext hgu) (Subtype.ext hgv))

/-- Encoded length of `relabelGraph G` bounded by a polynomial in `n = G.vertices.length` and
`m = (relabelGraph G).edges.length`. -/
theorem length_encGraph_relabelGraph_le (G : Graph) :
    (encGraph (relabelGraph G)).length ≤
      2 * (G.vertices.length * (2 * G.vertices.length + 1)) +
      (relabelGraph G).edges.length * (6 * G.vertices.length + 5) + 4 := by
  have hv : (encList encNat (relabelGraph G).vertices).length ≤
      G.vertices.length * (2 * G.vertices.length + 1) := by
    have h1 := length_encList_bound encNat (l := (relabelGraph G).vertices) (M := G.vertices.length)
      fun a ha => by
        rw [relabelGraph_vertices, List.mem_range] at ha
        exact (length_encNat_le_self' a).trans ha.le
    simpa [relabelGraph_vertices] using h1
  have he : (encList (encPair encNat encNat) (relabelGraph G).edges).length ≤
      (relabelGraph G).edges.length * (6 * G.vertices.length + 5) := by
    have h1 := length_encList_bound (encPair encNat encNat) (l := (relabelGraph G).edges)
      (M := 3 * G.vertices.length + 2) fun e he => by
        obtain ⟨h1, h2, _, _⟩ := mem_relabelGraph_edges.mp he
        rw [length_encPair]
        have ha := (length_encNat_le_self' e.1).trans h1.le
        have hb := (length_encNat_le_self' e.2).trans h2.le
        omega
    simpa [show 2 * (3 * G.vertices.length + 2) + 1 = 6 * G.vertices.length + 5 by ring] using h1
  rw [encGraph_apply, length_encPair]
  dsimp only
  omega

/-- `colorOf (relabelGraph G) ws` agrees with `colorOf G ws` along `relabelGraphInducedIso`. -/
theorem colorOf_relabelGraph {G : Graph} (hnd : G.vertices.Nodup) (ws : List ℕ)
    (x : { v // v ∈ (relabelGraph G).vertices }) :
    colorOf (relabelGraph G) ws x.1 = colorOf G ws (relabelGraphInducedIso hnd x).1 := by
  have hx : x.1 < G.vertices.length := List.mem_range.mp x.2
  simp only [colorOf, relabelGraph_vertices, relabelGraphInducedIso, RelIso.coe_fn_mk,
    Equiv.coe_fn_mk]
  have h1 : (List.range G.vertices.length).idxOf x.1 = x.1 := by
    have hnd_r : (List.range G.vertices.length).Nodup := List.nodup_range
    have hget := hnd_r.idxOf_getElem x.1 (by simpa using hx)
    simpa using hget
  have h2 : G.vertices.idxOf (G.vertices.getD x.1 0) = x.1 := by
    rw [List.getD_eq_getElem _ _ hx]
    exact hnd.idxOf_getElem x.1 hx
  rw [h1, h2]

/-- `relabelGraph` is computable in polynomial time. -/
theorem computableInPolyTime_relabelGraph :
    ComputableInPolyTime relabelGraph encGraph encGraph := by
  unfold relabelGraph
  have hn : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
    (length_list encNat).comp (encGraph_vertices_polyTime id')
  have hrangeU : ComputableInPolyTime (fun G : Graph => List.range G.vertices.length)
      encGraph (encList encUnary) := range.comp hn
  have hverts : ComputableInPolyTime (fun G : Graph => List.range G.vertices.length)
      encGraph (encList encNat) :=
    ofFunEq (mapWithInput (f := fun _ i => i) hrangeU
      (unary_to_binary.comp (snd encGraph encUnary))) fun G => by simp
  have hEdgesU : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.vertices.length).flatMap fun i =>
          ((List.range G.vertices.length).filter fun j =>
            decide (i < j) &&
              G.adjBool (G.vertices.getD i 0) (G.vertices.getD j 0)).map fun j => (i, j))
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrangeU ?_
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1)
        (encPair encGraph encUnary) encGraph := fst _ _
    have hi : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
        (encPair encGraph encUnary) encUnary := snd _ _
    have hR : ComputableInPolyTime (fun p : Graph × ℕ => List.range p.1.vertices.length)
        (encPair encGraph encUnary) (encList encUnary) := range.comp (hn.comp hG)
    have hfilt : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          (List.range p.1.vertices.length).filter fun j =>
            decide (p.2 < j) && p.1.adjBool (p.1.vertices.getD p.2 0) (p.1.vertices.getD j 0))
        (encPair encGraph encUnary) (encList encUnary) := by
      refine filterWithInput hR ?_
      have hG' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := hG.comp (fst _ _)
      have hi' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := hi.comp (fst _ _)
      have hj' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := snd _ _
      have hlt := unary_lt' hi' hj'
      have hvi := listGetDWithInput (encGraph_vertices_polyTime hG') hi' 0
      have hvj := listGetDWithInput (encGraph_vertices_polyTime hG') hj' 0
      have hadj := Graph.computableInPolyTime_adjBool.comp ((hG'.prod hvi).prod hvj)
      exact boolAnd hlt hadj
    refine mapWithInput hfilt ?_
    have hiB := unary_to_binary.comp (hi.comp (fst (encPair encGraph encUnary) encUnary))
    have hjB := unary_to_binary.comp (snd (encPair encGraph encUnary) encUnary)
    exact hiB.prod hjB
  exact encGraph_mk_polyTime hverts hEdgesU

/-! ### Base-3 constant-time lookup wrapper for `shortenPathCaps` on 9 inner capacities -/

/-- Base-3 encoding of 9 capacities (each in `{0, 1, 2}`). -/
def encodeBase3Len9 (cs : List ℕ) : ℕ :=
  cs.getD 0 0 + 3 * (cs.getD 1 0 + 3 * (cs.getD 2 0 + 3 * (cs.getD 3 0 +
    3 * (cs.getD 4 0 + 3 * (cs.getD 5 0 + 3 * (cs.getD 6 0 +
      3 * (cs.getD 7 0 + 3 * cs.getD 8 0)))))))

/-- Base-3 decoding of `n < 3^9` into a length-9 list of digits in `{0, 1, 2}`. -/
def decodeBase3Len9 (n : ℕ) : List ℕ :=
  [n % 3, (n / 3) % 3, (n / 9) % 3, (n / 27) % 3, (n / 81) % 3,
   (n / 243) % 3, (n / 729) % 3, (n / 2187) % 3, (n / 6561) % 3]

/-- Finite-domain lookup table (`< 3^10 = 59049`) wrapping `shortenPathCaps` for length-9 inner
capacity lists. -/
def shortenPath9Lookup (idx : ℕ) : List ℕ × ℕ :=
  if idx < 59049 then shortenPathCaps (idx % 3) (decodeBase3Len9 (idx / 3)) else ([], 0)

/-- Polynomial-time wrapper for `shortenPathCaps` on 9 inner capacities. -/
def shortenPath9 (r : ℕ) (cs : List ℕ) : List ℕ × ℕ :=
  shortenPath9Lookup ((if 2 ≤ r then 2 else r) + 3 * encodeBase3Len9 cs)

/-- Shifting `r ≥ 2` to `2` preserves `IsPathWBDDValid` on `capsToWeight r cs`. -/
private lemma isPathWBDDValid_capsToWeight_iff {r : ℕ} (hr : 2 ≤ r) {cs : List ℕ}
    (hcap : ∀ c ∈ cs, c ≤ 2) (S : Finset (Fin (cs.length + 2))) :
    IsPathWBDDValid r (cs.length + 2) (capsToWeight r cs) S ↔
      IsPathWBDDValid 2 (cs.length + 2) (capsToWeight 2 cs) S := by
  rw [isPathWBDDValid_iff, isPathWBDDValid_iff]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  by_cases h0 : v.1 = 0
  · have hv0 : v = ⟨0, by omega⟩ := Fin.ext h0
    rw [hv0, capsToWeight_zero, capsToWeight_zero]; omega
  · by_cases h1 : v.1 = cs.length + 1
    · have hv1 : v = ⟨cs.length + 1, by omega⟩ := Fin.ext h1
      rw [hv1, capsToWeight_last, capsToWeight_last]; omega
    · have hk : v.1 - 1 < cs.length := by omega
      have hvk : v = ⟨(v.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hc := hcap _ (List.getElem_mem hk)
      rw [hvk, capsToWeight_inner r cs (v.1 - 1) hk, capsToWeight_inner 2 cs (v.1 - 1) hk]
      omega

private lemma pathOpt_capsToWeight_eq {r : ℕ} (hr : 2 ≤ r) {cs : List ℕ}
    (hcap : ∀ c ∈ cs, c ≤ 2) :
    pathOpt r (cs.length + 2) (capsToWeight r cs) =
      pathOpt 2 (cs.length + 2) (capsToWeight 2 cs) := by
  rw [pathOpt_eq, pathOpt_eq]
  congr 1; ext k; simp only [Set.mem_ofPred_eq, isPathWBDDValid_capsToWeight_iff hr hcap]

private lemma charMatrix_capsToWeight_eq {r : ℕ} (hr : 2 ≤ r) {cs : List ℕ}
    (hcap : ∀ c ∈ cs, c ≤ 2) (x y : Fin 3) :
    charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y =
      charMatrix 2 (cs.length + 2) (by omega) (capsToWeight 2 cs) x y := by
  rw [charMatrix_eq, charMatrix_eq, pathOpt_capsToWeight_eq hr hcap,
    pathBoundaryMin_eq, pathBoundaryMin_eq]
  congr 2; ext m; simp only [Set.mem_ofPred_eq, isPathWBDDValid_capsToWeight_iff hr hcap]

private lemma shortenPath9_eq_mode {r : ℕ} {cs : List ℕ}
    (hlen : cs.length = 9) (hcap : ∀ c ∈ cs, c ≤ min 2 r) :
    shortenPath9 r cs = shortenPathCaps (if 2 ≤ r then 2 else r) cs := by
  have hex : cs = [cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, cs.getD 3 0, cs.getD 4 0,
      cs.getD 5 0, cs.getD 6 0, cs.getD 7 0, cs.getD 8 0] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi9 : i < 9 := by omega
    interval_cases i <;>
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show _ < cs.length by omega)]
  set c0 := cs.getD 0 0; set c1 := cs.getD 1 0; set c2 := cs.getD 2 0
  set c3 := cs.getD 3 0; set c4 := cs.getD 4 0; set c5 := cs.getD 5 0
  set c6 := cs.getD 6 0; set c7 := cs.getD 7 0; set c8 := cs.getD 8 0
  have hc_le : ∀ k (hk : k < 9), cs.getD k 0 ≤ 2 := fun k hk => by
    have hm : cs.getD k 0 ∈ cs := by
      rw [List.getD_eq_getElem cs 0 (by omega)]; exact List.getElem_mem (by omega)
    exact (hcap _ hm).trans (min_le_left _ _)
  have h0 : c0 ≤ 2 := hc_le 0 (by omega); have h1 : c1 ≤ 2 := hc_le 1 (by omega)
  have h2 : c2 ≤ 2 := hc_le 2 (by omega); have h3 : c3 ≤ 2 := hc_le 3 (by omega)
  have h4 : c4 ≤ 2 := hc_le 4 (by omega); have h5 : c5 ≤ 2 := hc_le 5 (by omega)
  have h6 : c6 ≤ 2 := hc_le 6 (by omega); have h7 : c7 ≤ 2 := hc_le 7 (by omega)
  have h8 : c8 ≤ 2 := hc_le 8 (by omega)
  set m := if 2 ≤ r then 2 else r
  have hm : m ≤ 2 := by dsimp only [m]; split_ifs <;> omega
  set e := encodeBase3Len9 cs
  have he_eq : e = c0 + 3 * (c1 + 3 * (c2 + 3 * (c3 + 3 * (c4 + 3 * (c5 + 3 * (c6 + 3 * (c7 +
      3 * c8))))))) := rfl
  have hlt : m + 3 * e < 59049 := by omega
  have hmod : (m + 3 * e) % 3 = m := by omega
  have hdiv : (m + 3 * e) / 3 = e := by omega
  have hdec : decodeBase3Len9 e = cs := by
    rw [hex]; unfold decodeBase3Len9
    simp only [List.cons.injEq, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  unfold shortenPath9 shortenPath9Lookup
  change (if m + 3 * e < 59049 then
    shortenPathCaps ((m + 3 * e) % 3) (decodeBase3Len9 ((m + 3 * e) / 3)) else ([], 0)) = _
  rw [ite_eq_left_iff.mpr (fun hn => (hn hlt).elim), hmod, hdiv, hdec]

/-- Full specification of `shortenPath9 r cs` for length-9 inner capacity lists `cs`. -/
theorem shortenPath9_spec {r : ℕ} {cs : List ℕ}
    (hlen : cs.length = 9) (hcap : ∀ c ∈ cs, c ≤ min 2 r) :
    let res := shortenPath9 r cs
    3 ≤ res.1.length ∧ res.1.length ≤ 8 ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
    pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
      pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
    ∀ x y : Fin 3,
      charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
        charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y := by
  by_cases hr2 : 2 ≤ r
  · have hres : shortenPath9 r cs = shortenPathCaps 2 cs := by
      simpa [hr2] using shortenPath9_eq_mode hlen hcap
    suffices ∀ res : List ℕ × ℕ, res = shortenPathCaps 2 cs →
        3 ≤ res.1.length ∧ res.1.length ≤ 8 ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
        pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
          pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
        ∀ x y : Fin 3,
          charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
            charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y from
      this (shortenPath9 r cs) hres
    rintro _ rfl
    have hcap2 : ∀ c ∈ cs, c ≤ min 2 2 := fun c hc => by have := hcap c hc; omega
    obtain ⟨h3, hmax, hrcap, hopt, hmat⟩ := shortenPathCaps_spec (r := 2) (by omega) hcap2
    have hle8 : (shortenPathCaps 2 cs).1.length ≤ 8 := by split_ifs at hmax <;> omega
    have hcap_cs2 : ∀ c ∈ cs, c ≤ 2 := fun c hc => by have := hcap c hc; omega
    have hcap_rep2 : ∀ c ∈ (shortenPathCaps 2 cs).1, c ≤ 2 := fun c hc => by
      have := hrcap c hc; omega
    refine ⟨h3, hle8, fun c hc => by have := hcap_rep2 c hc; omega, ?_, fun x y => ?_⟩
    · rw [pathOpt_capsToWeight_eq hr2 hcap_rep2, pathOpt_capsToWeight_eq hr2 hcap_cs2]
      exact hopt
    · rw [charMatrix_capsToWeight_eq hr2 hcap_rep2, charMatrix_capsToWeight_eq hr2 hcap_cs2]
      exact hmat x y
  · have hres : shortenPath9 r cs = shortenPathCaps r cs := by
      simpa [hr2] using shortenPath9_eq_mode hlen hcap
    suffices ∀ res : List ℕ × ℕ, res = shortenPathCaps r cs →
        3 ≤ res.1.length ∧ res.1.length ≤ 8 ∧ (∀ c ∈ res.1, c ≤ min 2 r) ∧
        pathOpt r (res.1.length + 2) (capsToWeight r res.1) + res.2 =
          pathOpt r (cs.length + 2) (capsToWeight r cs) ∧
        ∀ x y : Fin 3,
          charMatrix r (res.1.length + 2) (by omega) (capsToWeight r res.1) x y =
            charMatrix r (cs.length + 2) (by omega) (capsToWeight r cs) x y from
      this (shortenPath9 r cs) hres
    rintro _ rfl
    obtain ⟨h3, hmax, hrcap, hopt, hmat⟩ := shortenPathCaps_spec (r := r) (by omega) hcap
    have hle8 : (shortenPathCaps r cs).1.length ≤ 8 := by split_ifs at hmax <;> omega
    exact ⟨h3, hle8, hrcap, hopt, hmat⟩

private theorem mul3Add {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => a x + 3 * b x) enc encNat :=
  ofFunEq (binary_add.comp (ha.prod (binary_mul.comp ((const (encOut := encNat) 3).prod hb))))
    fun _ => rfl

private theorem computableInPolyTime_shortenPath9Lookup :
    ComputableInPolyTime shortenPath9Lookup encNat (encPair (encList encNat) encNat) :=
  computableInPolyTime_of_eq_const_ge 59049 shortenPath9Lookup fun n hn => by
    unfold shortenPath9Lookup
    exact ite_eq_right_iff.mpr fun h => (by omega : False).elim

private theorem computableInPolyTime_encodeBase3Len9 :
    ComputableInPolyTime encodeBase3Len9 (encList encNat) encNat := by
  have hg : ∀ k : ℕ, ComputableInPolyTime (fun l : List ℕ => l.getD k 0)
      (encList encNat) encNat := fun k =>
    listGetDWithInput id' (const (encOut := encUnary) k) 0
  have h8 := hg 8
  have h7 := mul3Add (hg 7) h8
  have h6 := mul3Add (hg 6) h7
  have h5 := mul3Add (hg 5) h6
  have h4 := mul3Add (hg 4) h5
  have h3 := mul3Add (hg 3) h4
  have h2 := mul3Add (hg 2) h3
  have h1 := mul3Add (hg 1) h2
  have h0 := mul3Add (hg 0) h1
  exact ofFunEq h0 fun _ => rfl

/-- `shortenPath9` is computable in polynomial time. -/
theorem computableInPolyTime_shortenPath9 :
    ComputableInPolyTime (fun p : ℕ × List ℕ => shortenPath9 p.1 p.2)
      (encPair encNat (encList encNat)) (encPair (encList encNat) encNat) := by
  have hr : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1)
      (encPair encNat (encList encNat)) encNat := fst _ _
  have hrMode : ComputableInPolyTime (fun p : ℕ × List ℕ => if 2 ≤ p.1 then 2 else p.1)
      (encPair encNat (encList encNat)) encNat :=
    ofFunEq (ComputableInPolyTime.ite (binary_le' (const (encOut := encNat) 2) hr)
      (const (encOut := encNat) 2) hr) fun _ => by simp
  have he : ComputableInPolyTime (fun p : ℕ × List ℕ => encodeBase3Len9 p.2)
      (encPair encNat (encList encNat)) encNat :=
    ofFunEq (computableInPolyTime_encodeBase3Len9.comp (snd encNat (encList encNat))) fun _ => rfl
  have hidx : ComputableInPolyTime
      (fun p : ℕ × List ℕ => (if 2 ≤ p.1 then 2 else p.1) + 3 * encodeBase3Len9 p.2)
      (encPair encNat (encList encNat)) encNat := mul3Add hrMode he
  have hcomp := computableInPolyTime_shortenPath9Lookup.comp hidx
  exact ofFunEq hcomp fun p => by
    rw [shortenPath9, Function.comp_apply]

end Papers.arxiv_2308_00501
