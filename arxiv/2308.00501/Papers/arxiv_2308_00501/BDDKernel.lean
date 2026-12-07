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

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2308_00501.WBDDKernel

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_00501.FeedbackEdgeNum
import Papers.arxiv_2308_00501.WBDDRules

/-!
# Section 6: Quadratic Kernel for Bounded-Degree Deletion (Proposition 23)

Combines exhaustive \textsc{WBDD} reduction (`wbddReduceExhaustive`), Rule 7 uniform weight shift
(`lemma_rr_weight_shift`), and the leaf-attachment gadget (`attachLeaves`, `leafGadgetGraph`,
`hasWBDDSolution_iff_leafGadget`, `fesNum_leafGadgetGraph_eq`) to prove **Proposition 23
(`thm:bdd_fen`, `main.tex:1001–1014`)**: **Bounded-Degree Deletion** (\textsc{BDD}) parameterized
by the feedback edge number $\mathrm{fen}$ admits an $O(\mathrm{fen}^2)$ vertex/edge kernel and
hence a polynomial kernel (`Cslib.Complexity.HasPolyKernel`).

## Main definitions

* `Papers.«arxiv-2308.00501».bddToWBDD`: zero-weight embedding of `BDDInstance` into
  `WBDDInstance`.
* `Papers.«arxiv-2308.00501».listMin`: minimum element of a list of natural numbers (0 on empty).
* `Papers.«arxiv-2308.00501».attachLeaves`: concrete polynomial-time leaf-attachment gadget on a
  canonically labeled graph.
* `Papers.«arxiv-2308.00501».bddKernel`: polynomial-time $O(\mathrm{fen}^2)$ kernelization for
  `BDD`.

## Main results

* `Papers.«arxiv-2308.00501».thm_bdd_fen`: **Proposition 23 (`thm:bdd_fen`)** with explicit
  `|V'| ≤ 900 · fen² + 30 · fen + 2`, `|E'| ≤ 900 · fen² + 30 · fen + 1`, and `fen' ≤ fen` bounds.
* `Papers.«arxiv-2308.00501».thm_bdd_fen_hasPolyKernel`: `HasPolyKernel` form for `(BDD, graphFEN)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Zero-weight embedding `BDD → WBDD` and list minimum -/

/-- Embed an unweighted \textsc{BDD} instance into \textsc{WBDD} with all vertex weights `0`. -/
def bddToWBDD (x : BDDInstance) : WBDDInstance :=
  ⟨x.graph, x.k, x.r, []⟩

/-- Unfolding characterization of `bddToWBDD`. -/
theorem bddToWBDD_eq (x : BDDInstance) : bddToWBDD x = ⟨x.graph, x.k, x.r, []⟩ := by
  exact (rfl : _ = bddToWBDD x).symm

/-- `bddToWBDD` preserves YES/NO membership between `BDD` and `WBDD`. -/
theorem bddToWBDD_mem_iff (x : BDDInstance) : bddToWBDD x ∈ WBDD ↔ x ∈ BDD := by
  rw [mem_WBDD_iff, mem_BDD_iff, bddToWBDD_eq, hasWBDDSolution_iff, hasBDDSolution_iff]
  refine exists_congr fun S => ?_
  rw [isWBDDSolution_iff, isBDDSolution_iff]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  have hcol : colorOf x.graph [] v.1 = 0 := by simp [colorOf]
  simp [hcol]

/-- `bddToWBDD` is computable in polynomial time. -/
theorem computableInPolyTime_bddToWBDD :
    ComputableInPolyTime bddToWBDD encBDD encWBDD :=
  (encWBDD_mk_polyTime (encBDD_graph_polyTime id') (encBDD_k_polyTime id')
    (encBDD_r_polyTime id') (const (encOut := encList encNat) [])).of_enc_eq
    fun x => congrArg encWBDD (bddToWBDD_eq x).symm

/-- Minimum element of a list of natural numbers (returning `0` on `[]`). -/
def listMin (ws : List ℕ) : ℕ :=
  ws.foldl (fun acc w => if w < acc then w else acc) (ws.getD 0 0)

private lemma foldl_min_le : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun a b => if b < a then b else a) acc ≤ acc ∧
    ∀ w ∈ l, l.foldl (fun a b => if b < a then b else a) acc ≤ w
  | [], acc => ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | a :: l, acc => by
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := foldl_min_le l (if a < acc then a else acc)
    refine ⟨h1.trans (by split_ifs <;> omega), fun w hw => ?_⟩
    rcases hw with rfl | hwl
    · exact h1.trans (by split_ifs <;> omega)
    · exact h2 w hwl

private lemma foldl_min_mem : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun a b => if b < a then b else a) acc = acc ∨
    l.foldl (fun a b => if b < a then b else a) acc ∈ l
  | [], _ => Or.inl rfl
  | a :: l, acc => by
    simp only [List.foldl_cons, List.mem_cons]
    rcases foldl_min_mem l (if a < acc then a else acc) with h | h
    · by_cases hlt : a < acc
      · simp only [hlt, ↓reduceIte] at h ⊢; exact Or.inr (Or.inl h)
      · simp only [hlt, ↓reduceIte] at h ⊢; exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- `listMin ws` is at most every element of `ws`. -/
theorem listMin_le {ws : List ℕ} {w : ℕ} (hw : w ∈ ws) : listMin ws ≤ w :=
  (foldl_min_le ws (ws.getD 0 0)).2 w hw

/-- For any nonempty list `ws`, `listMin ws ∈ ws`. -/
theorem listMin_mem {ws : List ℕ} (hne : ws ≠ []) : listMin ws ∈ ws := by
  rcases foldl_min_mem ws (ws.getD 0 0) with h | h
  · rw [listMin, h]
    cases ws with
    | nil => exact (hne rfl).elim
    | cons a _ => simp
  · exact h

/-- `listMin` is computable in polynomial time. -/
theorem computableInPolyTime_listMin :
    ComputableInPolyTime listMin (encList encNat) encNat := by
  have hinit : ComputableInPolyTime (fun ws : List ℕ => ws.getD 0 0) (encList encNat) encNat :=
    listGetDWithInput id' (const (encOut := encUnary) 0) 0
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 < p.1 then p.2 else p.1)
      (encPair encNat encNat) encNat :=
    (ComputableInPolyTime.ite (binary_lt' (snd encNat encNat) (fst encNat encNat))
      (snd encNat encNat) (fst encNat encNat)).of_enc_eq fun _ => by simp
  have hB : PolyBounded (fun ws : List ℕ => (encList encNat ws).length)
      (fun ws : List ℕ => (encList encNat ws).length) :=
    PolyBounded.of_forall_le 1 1 fun _ => by simp
  have hfold := ComputableInPolyTime.foldl' (encIn := encList encNat) (encA := encNat)
    (encB := encNat) (encL := encList encNat) id' hinit hstep hB fun ws i _ => by
      rcases foldl_min_mem (ws.take i) (ws.getD 0 0) with h | h
      · rw [h]
        cases ws with
        | nil => simp [encNat_apply]
        | cons a tl => exact length_encList_mem_le encNat (by simp)
      · exact length_encList_mem_le encNat (List.mem_of_mem_take h)
  exact hfold.of_enc_eq fun _ => rfl

/-! ### Concrete polynomial-time leaf-attachment gadget (`attachLeaves`) -/

/-- Attach `min n (ws.getD i 0)` fresh degree-1 leaves to each vertex `i < n = H.vertices.length`
using disjoint vertex IDs `n + i * n + t`. -/
def attachLeaves (H : Graph) (ws : List ℕ) : Graph :=
  let n := H.vertices.length
  let leafVerts := (List.range n).flatMap fun i =>
    (List.range (min n (ws.getD i 0))).map fun t => n + i * n + t
  let leafEdges := (List.range n).flatMap fun i =>
    (List.range (min n (ws.getD i 0))).map fun t => (i, n + i * n + t)
  ⟨List.range n ++ leafVerts, H.edges ++ leafEdges⟩

private lemma list_flatMap_length_le {α β : Type*} {l : List α} {f : α → List β} {M : ℕ}
    (hf : ∀ a ∈ l, (f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a (by simp)
    have h2 := ih fun b hb => hf b (by simp [hb])
    nlinarith

/-- Vertex count bound for `attachLeaves H ws`: at most `n + n²`. -/
theorem attachLeaves_vertices_length_le (H : Graph) (ws : List ℕ) :
    (attachLeaves H ws).vertices.length ≤ H.vertices.length + H.vertices.length ^ 2 := by
  unfold attachLeaves
  dsimp only
  rw [List.length_append, List.length_range]
  have hfl := list_flatMap_length_le (l := List.range H.vertices.length)
    (f := fun i => (List.range (min H.vertices.length (ws.getD i 0))).map
      fun t => H.vertices.length + i * H.vertices.length + t)
    (M := H.vertices.length) fun i _ => by
      rw [List.length_map, List.length_range]; exact Nat.min_le_left _ _
  rw [List.length_range] at hfl
  nlinarith

/-- Edge count bound for `attachLeaves H ws`: at most `|E(H)| + n²`. -/
theorem attachLeaves_edges_length_le (H : Graph) (ws : List ℕ) :
    (attachLeaves H ws).edges.length ≤ H.edges.length + H.vertices.length ^ 2 := by
  unfold attachLeaves
  dsimp only
  rw [List.length_append]
  have hfl := list_flatMap_length_le (l := List.range H.vertices.length)
    (f := fun i => (List.range (min H.vertices.length (ws.getD i 0))).map
      fun t => (i, H.vertices.length + i * H.vertices.length + t))
    (M := H.vertices.length) fun i _ => by
      rw [List.length_map, List.length_range]; exact Nat.min_le_left _ _
  rw [List.length_range] at hfl
  nlinarith

private lemma mem_attachLeaves_vertices {H : Graph} {ws : List ℕ}
    (hcap : ∀ i < H.vertices.length, ws.getD i 0 ≤ H.vertices.length) {u : ℕ} :
    u ∈ (attachLeaves H ws).vertices ↔
      u < H.vertices.length ∨
        ∃ i < H.vertices.length, ∃ t < ws.getD i 0,
          u = H.vertices.length + i * H.vertices.length + t := by
  unfold attachLeaves
  simp only [List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (hu | ⟨i, hi, t, ht, rfl⟩)
    · exact Or.inl hu
    · rw [Nat.min_eq_right (hcap i hi)] at ht
      exact Or.inr ⟨i, hi, t, ht, rfl⟩
  · rintro (hu | ⟨i, hi, t, ht, rfl⟩)
    · exact Or.inl hu
    · refine Or.inr ⟨i, hi, t, ?_, rfl⟩
      rwa [Nat.min_eq_right (hcap i hi)]

private lemma mem_attachLeaves_edges {H : Graph} {ws : List ℕ}
    (hcap : ∀ i < H.vertices.length, ws.getD i 0 ≤ H.vertices.length) {a b : ℕ} :
    (a, b) ∈ (attachLeaves H ws).edges ↔
      (a, b) ∈ H.edges ∨
        a < H.vertices.length ∧ ∃ t < ws.getD a 0,
          b = H.vertices.length + a * H.vertices.length + t := by
  unfold attachLeaves
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨i, hi, t, ht, rfl, rfl⟩)
    · exact Or.inl h
    · rw [Nat.min_eq_right (hcap i hi)] at ht
      exact Or.inr ⟨hi, t, ht, rfl⟩
  · rintro (h | ⟨ha, t, ht, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨a, ha, t, ?_, rfl, rfl⟩
      rwa [Nat.min_eq_right (hcap a ha)]

private lemma leaf_id_div_mod {n i t : ℕ} (ht : t < n) :
    (n + i * n + t - n) / n = i ∧ (n + i * n + t - n) % n = t := by
  have hn : 0 < n := by omega
  have hsub : n + i * n + t - n = t + n * i := by ring_nf; omega
  rw [hsub]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- When `H` has canonical vertices `List.range n`, all edges inside `[0, n)`, and
`ws.getD i 0 ≤ n` for all `i < n`, `(attachLeaves H ws).induced` is isomorphic to
`leafGadgetGraph H.induced (fun v => ws.getD v.1 0)`. -/
def attachLeavesIso {H : Graph} {ws : List ℕ}
    (hHv : H.vertices = List.range H.vertices.length)
    (hHe : ∀ e ∈ H.edges, e.1 < H.vertices.length ∧ e.2 < H.vertices.length)
    (hcap : ∀ i < H.vertices.length, ws.getD i 0 ≤ H.vertices.length) :
    (attachLeaves H ws).induced ≃g
      leafGadgetGraph H.induced (fun v => ws.getD v.1 0) := by
  set n := H.vertices.length
  have hmemH : ∀ u : ℕ, u ∈ H.vertices ↔ u < n := fun u => by
    rw [hHv, List.mem_range]
  have hleaf_decode : ∀ u : ℕ, u ∈ (attachLeaves H ws).vertices → ¬ u < n →
      (u - n) / n < n ∧ (u - n) % n < ws.getD ((u - n) / n) 0 ∧
        u = n + ((u - n) / n) * n + (u - n) % n := by
    intro u hu hge
    rcases (mem_attachLeaves_vertices hcap).mp hu with hlt | ⟨i, hi, t, ht, rfl⟩
    · exact (hge hlt).elim
    · have htn : t < n := lt_of_lt_of_le ht (hcap i hi)
      obtain ⟨hdiv, hmod⟩ := leaf_id_div_mod htn
      rw [hdiv, hmod]
      exact ⟨hi, ht, rfl⟩
  let toF : { u // u ∈ (attachLeaves H ws).vertices } →
      { v // v ∈ H.vertices } ⊕ Σ v : { v // v ∈ H.vertices }, Fin (ws.getD v.1 0) := fun u =>
    if hlt : u.1 < n then
      Sum.inl ⟨u.1, (hmemH u.1).mpr hlt⟩
    else
      have hd := hleaf_decode u.1 u.2 hlt
      Sum.inr ⟨⟨(u.1 - n) / n, (hmemH _).mpr hd.1⟩, ⟨(u.1 - n) % n, hd.2.1⟩⟩
  let invF : ({ v // v ∈ H.vertices } ⊕ Σ v : { v // v ∈ H.vertices }, Fin (ws.getD v.1 0)) →
      { u // u ∈ (attachLeaves H ws).vertices } := fun z =>
    match z with
    | Sum.inl v => ⟨v.1, (mem_attachLeaves_vertices hcap).mpr (Or.inl ((hmemH v.1).mp v.2))⟩
    | Sum.inr ⟨v, t⟩ =>
      ⟨n + v.1 * n + t.1, (mem_attachLeaves_vertices hcap).mpr
        (Or.inr ⟨v.1, (hmemH v.1).mp v.2, t.1, t.2, rfl⟩)⟩
  have hleft : Function.LeftInverse invF toF := fun u => by
    dsimp only [toF]
    by_cases hlt : u.1 < n
    · simp only [hlt, ↓reduceDIte, invF]
    · simp only [hlt, ↓reduceDIte, invF]
      have hd := hleaf_decode u.1 u.2 hlt
      exact Subtype.ext hd.2.2.symm
  have hright : Function.RightInverse invF toF := fun z => by
    cases z with
    | inl v =>
      have hv : v.1 < n := (hmemH v.1).mp v.2
      simp only [invF, toF, hv, ↓reduceDIte]
    | inr lt =>
      rcases lt with ⟨v, t⟩
      have hv : v.1 < n := (hmemH v.1).mp v.2
      have htn : t.1 < n := lt_of_lt_of_le t.2 (hcap v.1 hv)
      have hge : ¬ n + v.1 * n + t.1 < n := by omega
      obtain ⟨hdiv, hmod⟩ := leaf_id_div_mod htn
      simp only [invF, toF, hge, ↓reduceDIte]
      congr 1
      apply Sigma.ext
      · exact Subtype.ext hdiv
      · exact (Fin.heq_ext_iff (congrArg (fun k => ws.getD k 0) hdiv)).mpr hmod
  have hinv_adj : ∀ a b,
      (attachLeaves H ws).induced.Adj (invF a) (invF b) ↔
        (leafGadgetGraph H.induced (fun v => ws.getD v.1 0)).Adj a b := fun a b => by
    cases a with
    | inl u =>
      have hu : u.1 < n := (hmemH u.1).mp u.2
      cases b with
      | inl v =>
        have hv : v.1 < n := (hmemH v.1).mp v.2
        rw [leafGadgetGraph_adj_inl_inl]
        change (attachLeaves H ws).toSimpleGraph.Adj u.1 v.1 ↔ H.toSimpleGraph.Adj u.1 v.1
        rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj]
        refine and_congr_right fun _ => ?_
        rw [mem_attachLeaves_edges hcap, mem_attachLeaves_edges hcap]
        constructor
        · rintro ((h | ⟨_, _, _, h⟩) | (h | ⟨_, _, _, h⟩))
          · exact Or.inl h
          · omega
          · exact Or.inr h
          · omega
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
      | inr lt =>
        rcases lt with ⟨v, t⟩
        have hv : v.1 < n := (hmemH v.1).mp v.2
        have htn : t.1 < n := lt_of_lt_of_le t.2 (hcap v.1 hv)
        rw [leafGadgetGraph_adj_inl_inr]
        change (attachLeaves H ws).toSimpleGraph.Adj u.1 (n + v.1 * n + t.1) ↔ u = v
        rw [Graph.toSimpleGraph_adj, mem_attachLeaves_edges hcap, mem_attachLeaves_edges hcap]
        constructor
        · rintro ⟨_, (hH | ⟨_, t', ht', heq⟩) | (hH | ⟨hge, _⟩)⟩
          · exact (by have := (hHe _ hH).2; omega : False).elim
          · have ht'n : t' < n := lt_of_lt_of_le ht' (hcap u.1 hu)
            have h1 := leaf_id_div_mod (i := v.1) htn
            have h2 := leaf_id_div_mod (i := u.1) ht'n
            rw [heq] at h1
            exact Subtype.ext (h1.1.symm.trans h2.1).symm
          · exact (by have := (hHe _ hH).1; omega : False).elim
          · omega
        · rintro rfl
          refine ⟨by omega, Or.inl (Or.inr ⟨hu, t.1, t.2, rfl⟩)⟩
    | inr lt =>
      rcases lt with ⟨v, t⟩
      have hv : v.1 < n := (hmemH v.1).mp v.2
      have htn : t.1 < n := lt_of_lt_of_le t.2 (hcap v.1 hv)
      cases b with
      | inl u =>
        have hu : u.1 < n := (hmemH u.1).mp u.2
        rw [leafGadgetGraph_adj_inr_inl]
        change (attachLeaves H ws).toSimpleGraph.Adj (n + v.1 * n + t.1) u.1 ↔ u = v
        rw [Graph.toSimpleGraph_adj, mem_attachLeaves_edges hcap, mem_attachLeaves_edges hcap]
        constructor
        · rintro ⟨_, (hH | ⟨hge, _⟩) | (hH | ⟨_, t', ht', heq⟩)⟩
          · exact (by have := (hHe _ hH).1; omega : False).elim
          · omega
          · exact (by have := (hHe _ hH).2; omega : False).elim
          · have ht'n : t' < n := lt_of_lt_of_le ht' (hcap u.1 hu)
            have h1 := leaf_id_div_mod (i := v.1) htn
            have h2 := leaf_id_div_mod (i := u.1) ht'n
            rw [heq] at h1
            exact Subtype.ext (h1.1.symm.trans h2.1).symm
        · rintro rfl
          refine ⟨by omega, Or.inr (Or.inr ⟨hu, t.1, t.2, rfl⟩)⟩
      | inr lt2 =>
        rcases lt2 with ⟨v2, t2⟩
        rw [leafGadgetGraph_adj_inr_inr]
        change (attachLeaves H ws).toSimpleGraph.Adj (n + v.1 * n + t.1) (n + v2.1 * n + t2.1) ↔
          False
        rw [Graph.toSimpleGraph_adj, mem_attachLeaves_edges hcap, mem_attachLeaves_edges hcap]
        constructor
        · rintro ⟨_, (hH | ⟨hge, _⟩) | (hH | ⟨hge, _⟩)⟩
          · exact (by have := (hHe _ hH).1; omega : False).elim
          · omega
          · exact (by have := (hHe _ hH).1; omega : False).elim
          · omega
        · intro h; exact h.elim
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {a b} => by
        have h := hinv_adj (toF a) (toF b)
        rw [hleft a, hleft b] at h
        exact h.symm }

/-- `attachLeaves` is computable in polynomial time. -/
theorem computableInPolyTime_attachLeaves :
    ComputableInPolyTime (fun p : Graph × List ℕ => attachLeaves p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  have hH : ComputableInPolyTime (fun p : Graph × List ℕ => p.1)
      (encPair encGraph (encList encNat)) encGraph := fst _ _
  have hws : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd _ _
  have hnU : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.vertices.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (length_list encNat).comp (encGraph_vertices_polyTime hH)
  have hrangeU : ComputableInPolyTime (fun p : Graph × List ℕ => List.range p.1.vertices.length)
      (encPair encGraph (encList encNat)) (encList encUnary) := range.comp hnU
  have hbaseV : ComputableInPolyTime (fun p : Graph × List ℕ => List.range p.1.vertices.length)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    (mapWithInput (f := fun _ i => i) hrangeU
      (unary_to_binary.comp (snd (encPair encGraph (encList encNat)) encUnary))).of_enc_eq
      fun p => by simp
  have hcapRange : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => List.range (min q.1.1.vertices.length (q.1.2.getD q.2 0)))
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encUnary) := by
    have hfst := fst (encPair encGraph (encList encNat)) encUnary
    have hiU := snd (encPair encGraph (encList encNat)) encUnary
    exact range.comp (binary_min_unary' (hnU.comp hfst) (listGetDWithInput (hws.comp hfst) hiU 0))
  have hleafId : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
        r.1.1.1.vertices.length + r.1.2 * r.1.1.1.vertices.length + r.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encNat := by
    have h1 := fst (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
    have htU := snd (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
    have hnB := unary_to_binary.comp
      (hnU.comp ((fst (encPair encGraph (encList encNat)) encUnary).comp h1))
    have hiB := unary_to_binary.comp
      ((snd (encPair encGraph (encList encNat)) encUnary).comp h1)
    have htB := unary_to_binary.comp htU
    exact binary_add' (binary_add' hnB (binary_mul' hiB hnB)) htB
  have hleafV : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range p.1.vertices.length).flatMap fun i =>
          (List.range (min p.1.vertices.length (p.2.getD i 0))).map fun t =>
            p.1.vertices.length + i * p.1.vertices.length + t)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    flatMapWithInput hrangeU (mapWithInput hcapRange hleafId)
  have hleafE : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range p.1.vertices.length).flatMap fun i =>
          (List.range (min p.1.vertices.length (p.2.getD i 0))).map fun t =>
            (i, p.1.vertices.length + i * p.1.vertices.length + t))
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrangeU (mapWithInput hcapRange ?_)
    have h1 := fst (encPair (encPair encGraph (encList encNat)) encUnary) encUnary
    have hiB := unary_to_binary.comp
      ((snd (encPair encGraph (encList encNat)) encUnary).comp h1)
    exact hiB.prod hleafId
  have hV := (listAppend encNat).comp (hbaseV.prod hleafV)
  have hE := (listAppend (encPair encNat encNat)).comp ((encGraph_edges_polyTime hH).prod hleafE)
  exact (encGraph_mk_polyTime hV hE).of_enc_eq fun _ => rfl

/-- Polynomial bit-length bound for `attachLeaves H ws` when all edges of `H` lie in `[0, n)`. -/
private lemma length_encGraph_attachLeaves_le {H : Graph} {ws : List ℕ}
    (hHe : ∀ e ∈ H.edges, e.1 < H.vertices.length ∧ e.2 < H.vertices.length) :
    let n := H.vertices.length
    let M := n + n ^ 2
    (encGraph (attachLeaves H ws)).length ≤
      2 * (M * (2 * M + 1)) + (H.edges.length + n ^ 2) * (6 * M + 5) + 4 := by
  set n := H.vertices.length
  set M := n + n ^ 2
  have hv_le : ∀ v ∈ (attachLeaves H ws).vertices, v ≤ M := by
    intro v hv
    unfold attachLeaves at hv
    simp only [List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map] at hv
    rcases hv with h1 | ⟨i, hi, t, ht, rfl⟩
    · dsimp only [M]; nlinarith
    · have ht' : t < n := lt_of_lt_of_le ht (Nat.min_le_left _ _)
      have hprod : i * n + t < n * n := by
        have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      dsimp only [M]; nlinarith
  have he_le : ∀ e ∈ (attachLeaves H ws).edges, e.1 ≤ M ∧ e.2 ≤ M := by
    intro e he
    unfold attachLeaves at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at he
    rcases he with h1 | ⟨i, hi, t, ht, rfl⟩
    · obtain ⟨ha, hb⟩ := hHe e h1
      exact ⟨by dsimp only [M]; nlinarith, by dsimp only [M]; nlinarith⟩
    · have ht' : t < n := lt_of_lt_of_le ht (Nat.min_le_left _ _)
      have hprod : i * n + t < n * n := by
        have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      exact ⟨by dsimp only [M]; nlinarith, by dsimp only [M]; nlinarith⟩
  have hv_enc : (encList encNat (attachLeaves H ws).vertices).length ≤ M * (2 * M + 1) := by
    have h1 := length_encList_bound encNat (l := (attachLeaves H ws).vertices) (M := M)
      fun v hv => (length_encNat_le_self' v).trans (hv_le v hv)
    exact h1.trans (Nat.mul_le_mul_right _ (attachLeaves_vertices_length_le H ws))
  have he_enc : (encList (encPair encNat encNat) (attachLeaves H ws).edges).length ≤
      (H.edges.length + n ^ 2) * (6 * M + 5) := by
    have h1 := length_encList_bound (encPair encNat encNat) (l := (attachLeaves H ws).edges)
      (M := 3 * M + 2) fun e he => by
        obtain ⟨h1, h2⟩ := he_le e he
        rw [length_encPair]
        have ha := (length_encNat_le_self' e.1).trans h1
        have hb := (length_encNat_le_self' e.2).trans h2
        omega
    have hmul : 2 * (3 * M + 2) + 1 = 6 * M + 5 := by ring
    rw [hmul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (attachLeaves_edges_length_le H ws))
  have hgoal : (encGraph (attachLeaves H ws)).length ≤
      2 * (M * (2 * M + 1)) + (H.edges.length + n ^ 2) * (6 * M + 5) + 4 := by
    rw [encGraph_apply, length_encPair]
    dsimp only
    omega
  exact hgoal

/-! ### Kernelization for `BDD` (Proposition 23) -/

/-- Trivial YES-instance of `BDD` (empty graph, `k = 0`, `r = 0`, `fen = 0`). -/
def bddTrivialYes : BDDInstance :=
  ⟨⟨[], []⟩, 0, 0⟩

/-- Trivial NO-instance of `BDD` (single edge `(0, 1)`, `k = 0`, `r = 0`, `fen = 0`). -/
def bddTrivialNo : BDDInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, 0, 0⟩

private lemma bddTrivialYes_mem : bddTrivialYes ∈ BDD := by
  rw [mem_BDD_iff, hasBDDSolution_iff]
  refine ⟨∅, isBDDSolution_iff.mpr ⟨by simp, fun v _ => (List.not_mem_nil v.2).elim⟩⟩

private lemma bddTrivialNo_not_mem : bddTrivialNo ∉ BDD := by
  rw [mem_BDD_iff, hasBDDSolution_iff]
  rintro ⟨S, hS⟩
  rw [isBDDSolution_iff] at hS
  have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS.1)
  let v0 : { u // u ∈ bddTrivialNo.graph.vertices } := ⟨0, by simp [bddTrivialNo]⟩
  let v1 : { u // u ∈ bddTrivialNo.graph.vertices } := ⟨1, by simp [bddTrivialNo]⟩
  have hv0 : v0 ∉ S := by rw [hSempty]; exact Finset.notMem_empty _
  have hbd := hS.2 v0 hv0
  have hmem : v1 ∈ bddTrivialNo.graph.induced.neighborSet v0 \ (S : Set _) := by
    refine ⟨?_, by rw [hSempty]; simp⟩
    rw [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [bddTrivialNo, v0, v1])⟩
  have hne : (bddTrivialNo.graph.induced.neighborSet v0 \ (S : Set _)).Nonempty := ⟨v1, hmem⟩
  have hpos : (1 : ℕ∞) ≤ (bddTrivialNo.graph.induced.neighborSet v0 \ (S : Set _)).encard :=
    Set.one_le_encard_iff_nonempty.mpr hne
  have h0 : (1 : ℕ∞) ≤ (0 : ℕ∞) := le_trans hpos hbd
  exact absurd h0 (by decide)

private lemma graphFEN_bddTrivialYes : graphFEN bddTrivialYes.graph = 0 := by
  rw [graphFEN_eq, SimpleGraph.fesNum_def]
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le ⟨∅, SimpleGraph.isFeedbackEdgeSet_iff.mpr ⟨by simp, ?_⟩, by simp⟩
  intro v p hp
  exact (List.not_mem_nil v.2).elim

private lemma graphFEN_bddTrivialNo : graphFEN bddTrivialNo.graph = 0 := by
  rw [graphFEN_eq, SimpleGraph.fesNum_def]
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le ⟨∅, SimpleGraph.isFeedbackEdgeSet_iff.mpr ⟨by simp, ?_⟩, by simp⟩
  intro v p hp
  have h3 := hp.three_le_length
  have hnd := hp.support_nodup
  -- Support tail has length ≥ 3, all elements in a 2-element type, impossible!
  have hcard : Fintype.card { u // u ∈ bddTrivialNo.graph.vertices } ≤ 2 := by
    have h1 : Fintype.card { u // u ∈ bddTrivialNo.graph.vertices } =
        bddTrivialNo.graph.vertices.toFinset.card :=
      Fintype.card_of_subtype bddTrivialNo.graph.vertices.toFinset fun _ => List.mem_toFinset
    rw [h1]
    exact (List.toFinset_card_le _).trans (by simp [bddTrivialNo])
  have hlen : p.support.tail.length = p.length := by simp
  have hnodup_card :
      p.support.tail.length ≤ Fintype.card { u // u ∈ bddTrivialNo.graph.vertices } := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  omega

private lemma hasBDDSolution_iff_wbdd_zero {V : Type*} (G : SimpleGraph V) (r k : ℕ) :
    HasBDDSolution G r k ↔ HasWBDDSolution G r k (fun _ => 0) := by
  rw [hasBDDSolution_iff, hasWBDDSolution_iff]
  exact exists_congr fun S => by simp [isBDDSolution_iff, isWBDDSolution_iff]

/-- Graph isomorphism invariance of `HasBDDSolution`. -/
private lemma hasBDDSolution_iso_iff' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r k : ℕ} :
    HasBDDSolution G r k ↔ HasBDDSolution H r k := by
  rw [hasBDDSolution_iff_wbdd_zero G r k, hasBDDSolution_iff_wbdd_zero H r k]
  exact hasWBDDSolution_iso_iff e fun _ => rfl

/-- Polynomial-time $O(\mathrm{fen}^2)$ kernelization for `BDD` (`thm:bdd_fen`). -/
def bddKernel (x : BDDInstance) : BDDInstance :=
  let st := wbddReduceExhaustive (bddToWBDD x)
  if st.ok then
    if st.graph.vertices.length ≤ st.k then bddTrivialYes
    else
      let minW := listMin st.weights
      let ws' := st.weights.map (fun w => w - minW)
      let r' := st.r - minW
      ⟨attachLeaves (relabelGraph st.graph) ws', st.k, r'⟩
  else bddTrivialNo

/-- Unfolding characterization of `bddKernel`. -/
theorem bddKernel_eq (x : BDDInstance) :
    bddKernel x =
      let st := wbddReduceExhaustive (bddToWBDD x)
      if st.ok then
        if st.graph.vertices.length ≤ st.k then bddTrivialYes
        else
          let minW := listMin st.weights
          let ws' := st.weights.map (fun w => w - minW)
          let r' := st.r - minW
          ⟨attachLeaves (relabelGraph st.graph) ws', st.k, r'⟩
      else bddTrivialNo := by
  exact (rfl : _ = bddKernel x).symm

/-- Key weight-shift bound for a reduced nonempty \textsc{WBDD} state:
after subtracting `minW = listMin st.weights`, both `r' = st.r - minW` and every shifted vertex
weight satisfy `w' ≤ r' < st.graph.vertices.length`. -/
private lemma reduced_shifted_weight_lt {x : WBDDInstance} {st : WBDDState}
    (hinv : WBDDStateInv x st) (hred : WBDDReduced st) (hok : st.ok = true)
    (hpos : 0 < st.graph.vertices.length) :
    let minW := listMin st.weights
    minW ≤ st.r ∧
    (∀ v : { u // u ∈ st.graph.vertices }, minW ≤ colorOf st.graph st.weights v.1) ∧
    st.r - minW < st.graph.vertices.length ∧
    ∀ i < st.graph.vertices.length,
      (st.weights.map (fun w => w - minW)).getD i 0 < st.graph.vertices.length := by
  classical
  have hinv' := wbddStateInv_iff.mp hinv
  have hnd : st.graph.vertices.Nodup := hinv'.2.1
  have hwl : st.weights.length = st.graph.vertices.length := hinv'.2.2.1
  rcases wbddReduced_iff.mp hred with hf | ⟨hall, _⟩
  · rw [hok] at hf; cases hf
  · have hne : st.weights ≠ [] := fun h0 => by rw [h0] at hwl; simp at hwl; omega
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem (listMin_mem hne)
    have hidxv : idx < st.graph.vertices.length := by omega
    set v0 := st.graph.vertices[idx]
    have hv0_mem : v0 ∈ st.graph.vertices := List.getElem_mem hidxv
    have hcol_v0 : colorOf st.graph st.weights v0 = listMin st.weights := by
      rw [← hidx_eq]
      simp only [colorOf, v0, hnd.idxOf_getElem idx hidxv]
      simp [List.getD_eq_getElem?_getD, hidx]
    have hdeg_lt : vertDeg st.graph v0 < st.graph.vertices.length := by
      rw [vertDeg_eq_degree hnd hv0_mem, ← st.graph.induced.card_neighborFinset_eq_degree]
      have hsub : st.graph.induced.neighborFinset ⟨v0, hv0_mem⟩ ⊆
          (Finset.univ : Finset { u // u ∈ st.graph.vertices }).erase ⟨v0, hv0_mem⟩ := by
        intro u hu
        rw [Finset.mem_erase]
        rw [mem_neighborFinset] at hu
        exact ⟨hu.ne', Finset.mem_univ _⟩
      have hcard_u : (Finset.univ : Finset { u // u ∈ st.graph.vertices }).card =
          st.graph.vertices.length := by
        have h1 : Fintype.card { u // u ∈ st.graph.vertices } = st.graph.vertices.toFinset.card :=
          Fintype.card_of_subtype st.graph.vertices.toFinset fun _ => List.mem_toFinset
        rw [Finset.card_univ, h1, List.toFinset_card_of_nodup hnd]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_u] at h1
      omega
    have hlow0 := (hall v0 hv0_mem).1
    have hhigh0 := (hall v0 hv0_mem).2.1
    rw [hcol_v0] at hlow0 hhigh0
    have hmin_le_all : ∀ v : { u // u ∈ st.graph.vertices },
        listMin st.weights ≤ colorOf st.graph st.weights v.1 := fun v => by
      have hi : st.graph.vertices.idxOf v.1 < st.weights.length := by
        rw [hwl]; exact List.idxOf_lt_length_iff.mpr v.2
      have hcol : colorOf st.graph st.weights v.1 = st.weights[st.graph.vertices.idxOf v.1] := by
        simp only [colorOf]; simp [List.getD_eq_getElem?_getD, hi]
      rw [hcol]
      exact listMin_le (List.getElem_mem hi)
    refine ⟨hhigh0, hmin_le_all, by omega, fun i hi => ?_⟩
    have hiw : i < st.weights.length := by omega
    have hget : (st.weights.map (fun w => w - listMin st.weights)).getD i 0 =
        st.weights[i] - listMin st.weights := by
      rw [List.getD_eq_getElem _ _ (by simp [hiw]), List.getElem_map]
    have hcol_i : colorOf st.graph st.weights st.graph.vertices[i] = st.weights[i] := by
      simp only [colorOf, hnd.idxOf_getElem i hi]
      simp [List.getD_eq_getElem?_getD, hiw]
    have hhi_i := (hall st.graph.vertices[i] (List.getElem_mem hi)).2.1
    rw [hcol_i] at hhi_i
    rw [hget]
    omega

/-- Canonical vertex/edge setup for the non-trivial branch of `bddKernel x`. -/
private lemma bddKernel_nontrivial_setup (x : BDDInstance)
    (hok : (wbddReduceExhaustive (bddToWBDD x)).ok = true)
    (hvk : ¬ (wbddReduceExhaustive (bddToWBDD x)).graph.vertices.length ≤
      (wbddReduceExhaustive (bddToWBDD x)).k) :
    let st := wbddReduceExhaustive (bddToWBDD x)
    let H := relabelGraph st.graph
    let minW := listMin st.weights
    let ws' := st.weights.map (fun w => w - minW)
    st.graph.vertices.Nodup ∧
    st.weights.length = st.graph.vertices.length ∧
    graphFEN st.graph ≤ graphFEN x.graph ∧
    st.graph.vertices.length ≤ 30 * graphFEN x.graph ∧
    H.vertices.length = st.graph.vertices.length ∧
    H.edges.length ≤ 30 * graphFEN x.graph ∧
    H.vertices = List.range H.vertices.length ∧
    (∀ e ∈ H.edges, e.1 < H.vertices.length ∧ e.2 < H.vertices.length) ∧
    minW ≤ st.r ∧
    (∀ v : { u // u ∈ st.graph.vertices }, minW ≤ colorOf st.graph st.weights v.1) ∧
    st.r - minW < st.graph.vertices.length ∧
    ∀ i < H.vertices.length, ws'.getD i 0 ≤ H.vertices.length := by
  set wx := bddToWBDD x
  set st := wbddReduceExhaustive wx
  have hinv := wbddReduceExhaustive_inv wx
  have hinv' := wbddStateInv_iff.mp hinv
  have hred := wbddReduceExhaustive_reduced wx
  have hnd : st.graph.vertices.Nodup := hinv'.2.1
  have hwl : st.weights.length = st.graph.vertices.length := hinv'.2.2.1
  have hfen_st : graphFEN st.graph ≤ graphFEN x.graph := hinv'.2.2.2.2.2.2.2.2.1
  obtain ⟨hVE, hE⟩ := wbddReduceExhaustive_card_le hok
  have hfen_eq : graphFEN wx.graph = graphFEN x.graph := rfl
  rw [hfen_eq] at hE
  have hpos : 0 < (wbddReduceExhaustive wx).graph.vertices.length := by
    change 0 < st.graph.vertices.length; omega
  obtain ⟨hmin_r, hmin_all, hr'_lt, hws'_lt⟩ := reduced_shifted_weight_lt hinv hred hok hpos
  refine ⟨hnd, hwl, hfen_st, hVE.trans hE, by simp [relabelGraph_vertices], ?_,
    by simp [relabelGraph_vertices], ?_, hmin_r, hmin_all, hr'_lt, ?_⟩
  · rw [relabelGraph_edges_length hnd]; exact hE
  · intro e he
    obtain ⟨h1, h2, _, _⟩ := mem_relabelGraph_edges.mp he
    simp only [relabelGraph_vertices, List.length_range]; exact ⟨h1, h2⟩
  · intro i hi
    simp only [relabelGraph_vertices, List.length_range] at hi ⊢
    exact (hws'_lt i hi).le

/-- `bddKernel` preserves membership in `BDD`. -/
theorem bddKernel_mem_iff (x : BDDInstance) : bddKernel x ∈ BDD ↔ x ∈ BDD := by
  rw [bddKernel_eq]
  set wx := bddToWBDD x
  set st := wbddReduceExhaustive wx
  have hinv' := wbddStateInv_iff.mp (wbddReduceExhaustive_inv wx)
  have hnd : st.graph.vertices.Nodup := hinv'.2.1
  have hsol := hinv'.2.2.2.2.2.2.2.2.2
  have hwx : wx ∈ WBDD ↔ x ∈ BDD := bddToWBDD_mem_iff x
  rw [← hwx, mem_WBDD_iff, ← hsol]
  change (if st.ok = true then
      if st.graph.vertices.length ≤ st.k then bddTrivialYes
      else
        let minW := listMin st.weights
        let ws' := st.weights.map (fun w => w - minW)
        let r' := st.r - minW
        ⟨attachLeaves (relabelGraph st.graph) ws', st.k, r'⟩
    else bddTrivialNo) ∈ BDD ↔
      st.ok = true ∧ HasWBDDSolution st.graph.induced st.r st.k
        (fun v => colorOf st.graph st.weights v.1)
  by_cases hok : st.ok = true
  · simp only [hok, ↓reduceIte, true_and]
    by_cases hvk : st.graph.vertices.length ≤ st.k
    · simp only [hvk, ↓reduceIte]
      have hall : HasWBDDSolution st.graph.induced st.r st.k
          (fun v => colorOf st.graph st.weights v.1) := by
        classical
        rw [hasWBDDSolution_iff]
        refine ⟨Finset.univ, isWBDDSolution_iff.mpr
          ⟨?_, fun v hv => (hv (Finset.mem_univ v)).elim⟩⟩
        have h1 : (Finset.univ : Finset { u // u ∈ st.graph.vertices }).card =
            st.graph.vertices.toFinset.card :=
          Fintype.card_of_subtype st.graph.vertices.toFinset fun _ => List.mem_toFinset
        rw [h1, List.toFinset_card_of_nodup hnd]
        exact hvk
      exact ⟨fun _ => hall, fun _ => bddTrivialYes_mem⟩
    · simp only [hvk, ↓reduceIte, mem_BDD_iff]
      obtain ⟨_, hwl, _, _, _, _, hHv, hHe, hmin_r, hmin_all, _, hcap⟩ :=
        bddKernel_nontrivial_setup x hok hvk
      set minW := listMin st.weights
      set ws' := st.weights.map (fun w => w - minW)
      set H := relabelGraph st.graph
      let iso1 := attachLeavesIso hHv hHe hcap
      rw [hasBDDSolution_iso_iff' iso1, ← hasWBDDSolution_iff_leafGadget]
      let iso2 := relabelGraphInducedIso hnd
      have hw_match : ∀ v : { u // u ∈ H.vertices },
          ws'.getD v.1 0 = colorOf st.graph st.weights (iso2 v).1 - minW := fun v => by
        have hv : v.1 < st.graph.vertices.length := by
          simpa [H, relabelGraph_vertices] using v.2
        have hv' : v.1 < st.weights.length := hwl.symm ▸ hv
        rw [← colorOf_relabelGraph hnd st.weights v]
        have h1 : ws'.getD v.1 0 = st.weights[v.1] - minW := by
          dsimp only [ws']
          rw [List.getD_eq_getElem _ _ (by simp [hv']), List.getElem_map]
        have h2 : colorOf (relabelGraph st.graph) st.weights v.1 = st.weights[v.1] := by
          simp only [colorOf, relabelGraph_vertices]
          have hidx : (List.range st.graph.vertices.length).idxOf v.1 = v.1 := by
            have h := List.nodup_range.idxOf_getElem v.1 (by simpa using hv)
            simpa using h
          rw [hidx, List.getD_eq_getElem _ _ hv']
        rw [h1, h2]
      rw [hasWBDDSolution_iso_iff (wH := fun u => colorOf st.graph st.weights u.1 - minW)
        iso2 (fun v => (hw_match v).symm)]
      rw [hasWBDDSolution_iff, hasWBDDSolution_iff]
      exact exists_congr fun S => (lemma_rr_weight_shift hmin_r hmin_all S).symm
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, false_and]
    exact ⟨fun h => (bddTrivialNo_not_mem h).elim, False.elim⟩

/-- Quadratic vertex/edge bounds and parameter non-increase for `bddKernel x`:
`|V(G')| ≤ 900 · fen² + 30 · fen + 2`, `|E(G')| ≤ 900 · fen² + 30 · fen + 1`, and
`fen(G') ≤ fen(G)`. -/
theorem bddKernel_graph_bounds (x : BDDInstance) :
    (bddKernel x).graph.vertices.length ≤ 900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 2 ∧
    (bddKernel x).graph.edges.length ≤ 900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 1 ∧
    graphFEN (bddKernel x).graph ≤ graphFEN x.graph := by
  rw [bddKernel_eq]
  by_cases hok : (wbddReduceExhaustive (bddToWBDD x)).ok = true
  · simp only [hok, ↓reduceIte]
    by_cases hvk : (wbddReduceExhaustive (bddToWBDD x)).graph.vertices.length ≤
        (wbddReduceExhaustive (bddToWBDD x)).k
    · simp only [hvk, ↓reduceIte, bddTrivialYes, List.length_nil]
      refine ⟨by omega, by omega, ?_⟩
      rw [show graphFEN ⟨[], []⟩ = graphFEN bddTrivialYes.graph from rfl, graphFEN_bddTrivialYes]
      exact Nat.zero_le _
    · simp only [hvk, ↓reduceIte]
      obtain ⟨hnd, _, hfen_st, hn, hHn, hHm, hHv, hHe, _, _, _, hcap⟩ :=
        bddKernel_nontrivial_setup x hok hvk
      set st := wbddReduceExhaustive (bddToWBDD x)
      set f := graphFEN x.graph
      set n := st.graph.vertices.length
      set H := relabelGraph st.graph
      set ws' := st.weights.map (fun w => w - listMin st.weights)
      refine ⟨?_, ?_, ?_⟩
      · have h1 := attachLeaves_vertices_length_le H ws'
        rw [hHn] at h1
        have hsq : n ^ 2 ≤ (30 * f) ^ 2 := Nat.pow_le_pow_left hn 2
        nlinarith
      · have h1 := attachLeaves_edges_length_le H ws'
        rw [hHn] at h1
        have hsq : n ^ 2 ≤ (30 * f) ^ 2 := Nat.pow_le_pow_left hn 2
        nlinarith
      · rw [graphFEN_eq]
        rw [SimpleGraph.Iso.fesNum_eq (attachLeavesIso hHv hHe hcap),
          fesNum_leafGadgetGraph_eq, ← graphFEN_eq, relabelGraph_graphFEN_eq hnd]
        exact hfen_st
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, bddTrivialNo, List.length_cons,
      List.length_nil]
    refine ⟨by omega, by omega, ?_⟩
    rw [show graphFEN ⟨[0, 1], [(0, 1)]⟩ = graphFEN bddTrivialNo.graph from rfl,
      graphFEN_bddTrivialNo]
    exact Nat.zero_le _

/-- Polynomial bit-length bound for `encBDD (bddKernel x)` as a function of `graphFEN x.graph`. -/
theorem bddKernel_enc_length_le (x : BDDInstance) :
    (encBDD (bddKernel x)).length ≤
      (20000000 + (encBDD bddTrivialYes).length + (encBDD bddTrivialNo).length) *
        (graphFEN x.graph + 1) ^ 4 := by
  set C := 20000000 + (encBDD bddTrivialYes).length + (encBDD bddTrivialNo).length
  set f := graphFEN x.graph
  have h1pow : 1 ≤ (f + 1) ^ 4 := Nat.one_le_pow 4 (f + 1) (by omega)
  have hyes : (encBDD bddTrivialYes).length ≤ C * (f + 1) ^ 4 :=
    (show (encBDD bddTrivialYes).length ≤ C by dsimp [C]; omega).trans
      (Nat.le_mul_of_pos_right C h1pow)
  have hno : (encBDD bddTrivialNo).length ≤ C * (f + 1) ^ 4 :=
    (show (encBDD bddTrivialNo).length ≤ C by dsimp [C]; omega).trans
      (Nat.le_mul_of_pos_right C h1pow)
  rw [bddKernel_eq]
  by_cases hok : (wbddReduceExhaustive (bddToWBDD x)).ok = true
  · simp only [hok, ↓reduceIte]
    by_cases hvk : (wbddReduceExhaustive (bddToWBDD x)).graph.vertices.length ≤
        (wbddReduceExhaustive (bddToWBDD x)).k
    · simp only [hvk, ↓reduceIte]; exact hyes
    · simp only [hvk, ↓reduceIte]
      obtain ⟨_, _, _, hn, hHn, hHm, _, hHe, _, _, hr'_lt, _⟩ :=
        bddKernel_nontrivial_setup x hok hvk
      set st := wbddReduceExhaustive (bddToWBDD x)
      set n := st.graph.vertices.length
      set H := relabelGraph st.graph
      set minW := listMin st.weights
      set ws' := st.weights.map (fun w => w - minW)
      have hG_enc := length_encGraph_attachLeaves_le (ws := ws') hHe
      dsimp only at hG_enc
      rw [hHn] at hG_enc
      set M := n + n ^ 2
      have hM_le : M ≤ 930 * (f + 1) ^ 2 := by
        have hsq : n ^ 2 ≤ (30 * f) ^ 2 := Nat.pow_le_pow_left hn 2
        dsimp only [M]; nlinarith
      have hEm_le : H.edges.length + n ^ 2 ≤ 930 * (f + 1) ^ 2 := by
        have hsq : n ^ 2 ≤ (30 * f) ^ 2 := Nat.pow_le_pow_left hn 2
        nlinarith
      have hM1 : M * (2 * M + 1) ≤ (930 * (f + 1) ^ 2) * (2 * (930 * (f + 1) ^ 2) + 1) :=
        Nat.mul_le_mul hM_le (by omega)
      have hM2 : (H.edges.length + n ^ 2) * (6 * M + 5) ≤
          (930 * (f + 1) ^ 2) * (6 * (930 * (f + 1) ^ 2) + 5) :=
        Nat.mul_le_mul hEm_le (by omega)
      set P2 := (f + 1) ^ 2
      set P4 := (f + 1) ^ 4
      have hP2_pos : 1 ≤ P2 := Nat.one_le_pow 2 (f + 1) (by omega)
      have hP2_sq : P2 * P2 = P4 := by dsimp only [P2, P4]; ring
      have hG_poly : (encGraph (attachLeaves H ws')).length ≤ 9000000 * P4 := by
        have hP2_le_P4 : P2 ≤ P4 := by
          rw [← hP2_sq]; exact Nat.le_mul_of_pos_right P2 hP2_pos
        have h1 : (930 * P2) * (2 * (930 * P2) + 1) ≤ 1750000 * P4 := by
          calc (930 * P2) * (2 * (930 * P2) + 1)
              = 1729800 * (P2 * P2) + 930 * P2 := by ring
            _ = 1729800 * P4 + 930 * P2 := by rw [hP2_sq]
            _ ≤ 1750000 * P4 := by omega
        have h2 : (930 * P2) * (6 * (930 * P2) + 5) ≤ 5200000 * P4 := by
          calc (930 * P2) * (6 * (930 * P2) + 5)
              = 5189400 * (P2 * P2) + 4650 * P2 := by ring
            _ = 5189400 * P4 + 4650 * P2 := by rw [hP2_sq]
            _ ≤ 5200000 * P4 := by omega
        change (encGraph (attachLeaves H ws')).length ≤
          2 * (M * (2 * M + 1)) + (H.edges.length + n ^ 2) * (6 * M + 5) + 4 at hG_enc
        have h1' : M * (2 * M + 1) ≤ 1750000 * P4 := hM1.trans h1
        have h2' : (H.edges.length + n ^ 2) * (6 * M + 5) ≤ 5200000 * P4 := hM2.trans h2
        have hP4_1 : 1 ≤ P4 := h1pow
        omega
      have hfp : f ≤ P4 := by
        have h1 : f + 1 ≤ P4 := by
          simpa using Nat.pow_le_pow_right (show 1 ≤ f + 1 by omega) (show 1 ≤ 4 by omega)
        omega
      have hk_enc : (encNat st.k).length ≤ 30 * P4 := by
        have hk1 : (encNat st.k).length ≤ 30 * f := (length_encNat_le_self' st.k).trans (by omega)
        omega
      have hr_enc : (encNat (st.r - minW)).length ≤ 30 * P4 := by
        have hr'_lt' : st.r - minW < n := hr'_lt
        have hr1 : (encNat (st.r - minW)).length ≤ 30 * f :=
          (length_encNat_le_self' _).trans (by omega)
        omega
      have htot : (encBDD ⟨attachLeaves H ws', st.k, st.r - minW⟩).length =
          2 * (encGraph (attachLeaves H ws')).length + 1 +
          (2 * (encNat st.k).length + 1 + (encNat (st.r - minW)).length) := by
        rw [encBDD_apply, length_encPair, length_encPair]
      have hC_ge : 20000000 ≤ C := by dsimp [C]; omega
      have hCP : 20000000 * P4 ≤ C * P4 := Nat.mul_le_mul_right P4 hC_ge
      change (encBDD ⟨attachLeaves H ws', st.k, st.r - minW⟩).length ≤ C * P4
      omega
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hno

/-- `bddKernel` is computable in polynomial time. -/
theorem computableInPolyTime_bddKernel :
    ComputableInPolyTime bddKernel encBDD encBDD := by
  have hst : ComputableInPolyTime (fun x : BDDInstance => wbddReduceExhaustive (bddToWBDD x))
      encBDD encWBDDState :=
    (computableInPolyTime_wbddReduceExhaustive.comp computableInPolyTime_bddToWBDD).of_enc_eq
      fun _ => rfl
  have hok := encWBDDState_ok_polyTime hst
  have hG := encWBDDState_graph_polyTime hst
  have hk := encWBDDState_k_polyTime hst
  have hr := encWBDDState_r_polyTime hst
  have hws := encWBDDState_weights_polyTime hst
  have hnv : ComputableInPolyTime
      (fun x : BDDInstance => (wbddReduceExhaustive (bddToWBDD x)).graph.vertices.length)
      encBDD encNat :=
    unary_to_binary.comp ((length_list encNat).comp (encGraph_vertices_polyTime hG))
  have hvk : ComputableInPolyTime
      (fun x : BDDInstance =>
        decide ((wbddReduceExhaustive (bddToWBDD x)).graph.vertices.length ≤
          (wbddReduceExhaustive (bddToWBDD x)).k))
      encBDD encBool := binary_le' hnv hk
  have hminW : ComputableInPolyTime
      (fun x : BDDInstance => listMin (wbddReduceExhaustive (bddToWBDD x)).weights)
      encBDD encNat :=
    (computableInPolyTime_listMin.comp hws).of_enc_eq fun _ => rfl
  have hws' : ComputableInPolyTime
      (fun x : BDDInstance =>
        (wbddReduceExhaustive (bddToWBDD x)).weights.map
          fun w => w - listMin (wbddReduceExhaustive (bddToWBDD x)).weights)
      encBDD (encList encNat) :=
    mapWithInput hws (binary_sub' (snd encBDD encNat) (hminW.comp (fst encBDD encNat)))
  have hr' := binary_sub' hr hminW
  have hrel : ComputableInPolyTime
      (fun x : BDDInstance => relabelGraph (wbddReduceExhaustive (bddToWBDD x)).graph)
      encBDD encGraph :=
    (computableInPolyTime_relabelGraph.comp hG).of_enc_eq fun _ => rfl
  have hG' : ComputableInPolyTime
      (fun x : BDDInstance =>
        attachLeaves (relabelGraph (wbddReduceExhaustive (bddToWBDD x)).graph)
          ((wbddReduceExhaustive (bddToWBDD x)).weights.map
            fun w => w - listMin (wbddReduceExhaustive (bddToWBDD x)).weights))
      encBDD encGraph :=
    (computableInPolyTime_attachLeaves.comp (hrel.prod hws')).of_enc_eq fun _ => rfl
  have hmain := encBDD_mk_polyTime hG' hk hr'
  have hbr1 := ComputableInPolyTime.ite hvk (const (encOut := encBDD) bddTrivialYes) hmain
  have hbr2 := ComputableInPolyTime.ite hok hbr1 (const (encOut := encBDD) bddTrivialNo)
  exact hbr2.of_enc_eq fun x => congrArg encBDD (by rw [bddKernel_eq]; simp)

/-- **Proposition 23 (`thm:bdd_fen`, `main.tex:1001–1014`)**:
**Bounded-Degree Deletion** (\textsc{BDD}) parameterized by the feedback edge number $\mathrm{fen}$
admits a polynomial-time kernelization `bddKernel` whose output graph has at most
`900 · fen(G)² + 30 · fen(G) + 2` vertices, at most `900 · fen(G)² + 30 · fen(G) + 1` edges, and
feedback edge number at most `fen(G)`. -/
theorem thm_bdd_fen :
    ComputableInPolyTime bddKernel encBDD encBDD ∧
    (∀ x, bddKernel x ∈ BDD ↔ x ∈ BDD) ∧
    (∀ x, (bddKernel x).graph.vertices.length ≤
        900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 2 ∧
      (bddKernel x).graph.edges.length ≤
        900 * graphFEN x.graph ^ 2 + 30 * graphFEN x.graph + 1 ∧
      graphFEN (bddKernel x).graph ≤ graphFEN x.graph) :=
  ⟨computableInPolyTime_bddKernel, bddKernel_mem_iff, bddKernel_graph_bounds⟩

/-- **Proposition 23 (`thm:bdd_fen`), `HasPolyKernel` form**:
`(BDD, graphFEN)` admits a polynomial kernel. -/
theorem thm_bdd_fen_hasPolyKernel :
    HasPolyKernel encBDD (fun x => graphFEN x.graph) BDD := by
  let C := 20000000 + (encBDD bddTrivialYes).length + (encBDD bddTrivialNo).length
  refine ⟨bddKernel, fun f => C * (f + 1) ^ 4, ?_, ?_⟩
  · fun_prop
  · refine ⟨computableInPolyTime_bddKernel, bddKernel_mem_iff, bddKernel_enc_length_le, fun x => ?_⟩
    have hfen := (bddKernel_graph_bounds x).2.2
    have hC1 : 1 ≤ C := by dsimp [C]; omega
    have hfp : graphFEN x.graph ≤ (graphFEN x.graph + 1) ^ 4 := by
      have h1 : graphFEN x.graph + 1 ≤ (graphFEN x.graph + 1) ^ 4 := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ graphFEN x.graph + 1 by omega)
          (show 1 ≤ 4 by omega)
      omega
    exact hfen.trans (hfp.trans (Nat.le_mul_of_pos_left _ hC1))

end Papers.arxiv_2308_00501
