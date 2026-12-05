module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.AvoidanceBounds
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturated Eulerian Witnesses and Crown Graphs for arXiv:2304.11021

This module formalizes the crown-graph and order-12/13 saturated Eulerian witnesses from
Section 5 (`sec:index`) of G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding
Eulerian circuits* (`arXiv:2304.11021`):

1. **Fast pure-`Nat` Eulerian, avoidance, and automorphism checkers**:
   `circuitOkNat`, `tailPairsAvoidingNat`, `allPairsAvoidingNat`, `isAutNat`, and
   `autsCoverTargetsNat`, bridging decidable `Nat`/`Bool` verification to `Walk.IsEulerian`,
   `MutuallyAvoidingEulerian`, `IsEulerianGraph`, and `SimpleGraph.Iso` on `Fin n`.
2. **Crown graphs $K^*_{2r+1,2r+1}$ (`Eulerian.tex:799-825`)**:
   - General Eulerianness, vertex transitivity, and upper bound `avoidanceIndex ≤ p - 1` for
     odd `p ≥ 3`.
   - Exact saturation proofs `(crownGraph 5).avoidanceIndex = 4` (`K^*_{5,5}`) and
     `(crownGraph 7).avoidanceIndex = 6` (`K^*_{7,7}`), using the paper's explicit circuits.
3. **Order-12 and order-13 saturated 4-regular witnesses (`Eulerian.tex:852-870`)**:
   - `k66MinusC8C4` (`fig:n12ind4`): 4-regular, bipartite, saturated (`avoidanceIndex = 4`),
     and not vertex-transitive (`¬ ∀ u v, ∃ φ, φ u = v`).
   - The three order-12 Cayley saturated graphs (`circulantGraph {1, 3}` on `ZMod 12`,
     `circulantGraph {1, 5}` on `ZMod 12`, and `circulantGraph {(1,0),(3,0),(0,1)}` on
     `ZMod 6 × ZMod 2`), all bipartite.
   - The order-13 non-bipartite saturated circulant `circulantGraph {1, 3}` on `ZMod 13`.
   - `order12FourRegInd1` (`fig:n12ind1`): 4-regular and Eulerian (its non-doubly-Eulerian proof
     is combined with `thm:4regind1` in `AvoidanceIndex.lean`).

## Main declarations

- `Papers.arxiv_2304_11021.crownGraph_isEulerianGraph`,
  `Papers.arxiv_2304_11021.crownGraph_avoidanceIndex_le`
- `Papers.arxiv_2304_11021.avoidanceIndex_crownGraph_five`,
  `Papers.arxiv_2304_11021.isSaturatedEulerian_crownGraph_five`,
  `Papers.arxiv_2304_11021.avoidanceIndex_crownGraph_seven`,
  `Papers.arxiv_2304_11021.isSaturatedEulerian_crownGraph_seven`
- `Papers.arxiv_2304_11021.k66MinusC8C4_isSaturatedEulerian`,
  `Papers.arxiv_2304_11021.k66MinusC8C4_isBipartite`,
  `Papers.arxiv_2304_11021.k66MinusC8C4_not_vertexTransitive`
- `Papers.arxiv_2304_11021.circulant_zmod12_1_3_isSaturatedEulerian`,
  `Papers.arxiv_2304_11021.circulant_zmod12_1_5_isSaturatedEulerian`,
  `Papers.arxiv_2304_11021.cayley_zmod6_zmod2_isSaturatedEulerian`,
  `Papers.arxiv_2304_11021.circulant_zmod13_1_3_isSaturatedEulerian`,
  `Papers.arxiv_2304_11021.circulant_zmod13_1_3_not_isBipartite`,
  `Papers.arxiv_2304_11021.order12FourRegInd1_isEulerianGraph`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 5 `sec:index`):
- `K^*_{5,5}` (`Eulerian.tex:801-810`), `K^*_{7,7}` (`Eulerian.tex:811-825`).
- Order-12 Cayley and `fig:n12ind4` saturated graphs (`Eulerian.tex:852-859`).
- Order-13 non-bipartite `circulantGraph {1, 3}` (`Eulerian.tex:861`).
- `fig:n12ind1` (`Eulerian.tex:863-870`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Fast Pure-`Nat` Eulerian, Avoiding, and Automorphism Checkers -/

section NatGraphChecks

/-- Degree of vertex `u` computed directly via `List.range n` and a boolean adjacency oracle. -/
@[expose] def natDegree (n : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) : ℕ :=
  ((List.range n).filter (adj u ·)).length

/-- Canonical unordered edge representation on `ℕ`. -/
@[expose] def normEdgeNat (u v : ℕ) : ℕ × ℕ :=
  if u ≤ v then (u, v) else (v, u)

/-- Unordered edge list of a vertex walk `l : List ℕ`. -/
@[expose] def edgesNat : List ℕ → List (ℕ × ℕ)
  | a :: b :: t => normEdgeNat a b :: edgesNat (b :: t)
  | _ => []

/-- Check that every consecutive pair of vertices in `l` is adjacent under `adj`. -/
@[expose] def adjChainNat (adj : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: t => adj a b && adjChainNat adj (b :: t)
  | _ => true

/-- Check that a list of unordered pairs has no duplicates. -/
@[expose] def listNodupNat : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupNat xs

/-- Check that `l : List ℕ` represents a valid closed Eulerian trail of length `m` at `u0` in an
`n`-vertex graph with `m` edges. -/
@[expose] def circuitOkNat (n m : ℕ) (adj : ℕ → ℕ → Bool) (u0 : ℕ) (l : List ℕ) : Bool :=
  l.head? == some u0 && l.getLast? == some u0 && l.length == m + 1 &&
    l.all (· < n) && adjChainNat adj l && listNodupNat (edgesNat l)

/-- Check that two nonempty vertex tails `l₁, l₂` avoid each other at every interior step (i.e. all
positions except the last, which is the common closing vertex `u0`). -/
@[expose] def tailPairsAvoidingNat (adj : ℕ → ℕ → Bool) : List ℕ → List ℕ → Bool
  | [_], [_] => true
  | x :: x' :: xs, y :: y' :: ys =>
    (x != y && !(adj x y)) && tailPairsAvoidingNat adj (x' :: xs) (y' :: ys)
  | _, _ => false

/-- Check that `x` avoids every walk in `ys` at all interior steps. -/
@[expose] def listTailAvoidingNat (adj : ℕ → ℕ → Bool) (x : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | y :: ys => tailPairsAvoidingNat adj x.tail y.tail && listTailAvoidingNat adj x ys

/-- Check that every pair of distinct walks in `ls` is avoiding at all interior steps. -/
@[expose] def allPairsAvoidingNat (adj : ℕ → ℕ → Bool) : List (List ℕ) → Bool
  | [] => true
  | x :: xs => listTailAvoidingNat adj x xs && allPairsAvoidingNat adj xs

/-- Inverse permutation on `0..n-1` computed as a list. -/
@[expose] def invPermNat (n : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).map fun i ↦ ((List.range n).find? fun j ↦ p.getD j 0 == i).getD 0

/-- Check that `p : List ℕ` defines an adjacency-preserving bijection on `0..n-1`. -/
def isAutNat (n : ℕ) (adj : ℕ → ℕ → Bool) (p : List ℕ) : Bool :=
  let q := invPermNat n p
  p.length == n && q.length == n &&
    (List.range n).all (fun i ↦
      p.getD i n < n && q.getD i n < n &&
      q.getD (p.getD i n) n == i && p.getD (q.getD i n) n == i) &&
    (List.range n).all (fun u ↦
      (List.range n).all fun v ↦ adj u v == adj (p.getD u n) (p.getD v n))

/-- Check that every vertex in `targets` is the image of `u0` under an automorphism in `auts`. -/
@[expose] def autsCoverTargetsNat (n u0 : ℕ) (adj : ℕ → ℕ → Bool) (targets : List ℕ)
    (auts : List (List ℕ)) : Bool :=
  auts.all (isAutNat n adj) &&
    targets.all fun v ↦ auts.any fun p ↦ p.getD u0 n == v

private lemma list_getLastD_eq {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []),
      l.getLastD d = l[l.length - 1]'(by cases l <;> simp at hl ⊢)
  | [_], _, _ => rfl
  | _ :: b :: t, d, _ => by
    simpa [List.getLastD_cons] using list_getLastD_eq (b :: t) d (List.cons_ne_nil _ _)

private lemma listNodupNat_nodup : ∀ {l : List (ℕ × ℕ)}, listNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, listNodupNat_nodup h.2⟩
    have hany : xs.any (· == x) = true := List.any_eq_true.mpr ⟨x, hx, by simp⟩
    rw [h.1] at hany
    exact Bool.noConfusion hany

private lemma adjChainNat_getElem {adj : ℕ → ℕ → Bool} :
    ∀ {l : List ℕ}, adjChainNat adj l = true →
      ∀ (i : ℕ) (hi : i + 1 < l.length), adj (l[i]'(by omega)) (l[i + 1]'hi) = true
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: b :: t, h, i, hi => by
    simp only [adjChainNat, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact adjChainNat_getElem h.2 i' (by simp at hi ⊢; omega)

private lemma edgesNat_length : ∀ l : List ℕ, (edgesNat l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by simp [edgesNat, edgesNat_length (b :: t)]

private lemma edgesNat_getElem :
    ∀ {l : List ℕ} (i : ℕ) (hi : i + 1 < l.length),
      (edgesNat l)[i]'(by rw [edgesNat_length]; omega) =
        normEdgeNat (l[i]'(by omega)) (l[i + 1]'hi)
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | _ :: _ :: _, 0, _ => rfl
  | _ :: b :: t, i + 1, hi => edgesNat_getElem (l := b :: t) i (by simp at hi ⊢; omega)

private lemma normEdgeNat_eq_iff (u₁ v₁ u₂ v₂ : ℕ) :
    normEdgeNat u₁ v₁ = normEdgeNat u₂ v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  dsimp only [normEdgeNat]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

private lemma tailPairsAvoidingNat_getElem {adj : ℕ → ℕ → Bool} :
    ∀ l₁ l₂ : List ℕ,
      tailPairsAvoidingNat adj l₁ l₂ = true →
      l₁.length = l₂.length ∧
        ∀ (i : ℕ) (hi₁ : i + 1 < l₁.length) (hi₂ : i + 1 < l₂.length),
          l₁[i]'(by omega) ≠ l₂[i]'(by omega) ∧
          adj (l₁[i]'(by omega)) (l₂[i]'(by omega)) = false
  | [], l₂, h => by cases l₂ <;> simp [tailPairsAvoidingNat] at h
  | [_], l₂, h => by
    cases l₂ with
    | nil => simp [tailPairsAvoidingNat] at h
    | cons _ ys =>
      cases ys with
      | nil => exact ⟨rfl, fun i hi₁ _ ↦ by simp at hi₁⟩
      | cons _ _ => simp [tailPairsAvoidingNat] at h
  | x :: x' :: xs, l₂, h => by
    cases l₂ with
    | nil => simp [tailPairsAvoidingNat] at h
    | cons y ys =>
      cases ys with
      | nil => simp [tailPairsAvoidingNat] at h
      | cons y' ys =>
        simp only [tailPairsAvoidingNat, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
        obtain ⟨hlen, hrec⟩ := tailPairsAvoidingNat_getElem (x' :: xs) (y' :: ys) h.2
        refine ⟨by simp at hlen ⊢; omega, fun i hi₁ hi₂ ↦ ?_⟩
        cases i with
        | zero => exact ⟨h.1.1, h.1.2⟩
        | succ i' =>
          exact hrec i' (by simp at hi₁ ⊢; omega) (by simp at hi₂ ⊢; omega)

private lemma listTailAvoidingNat_mem {adj : ℕ → ℕ → Bool} {x : List ℕ} :
    ∀ {ys : List (List ℕ)}, listTailAvoidingNat adj x ys = true →
      ∀ (j : ℕ) (hj : j < ys.length),
        tailPairsAvoidingNat adj x.tail ys[j].tail = true
  | [], _, _, hj => by simp at hj
  | _ :: _, h, 0, _ => (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: ys, h, j + 1, hj =>
    listTailAvoidingNat_mem (Bool.and_eq_true _ _ |>.mp h).2 j (by simp at hj ⊢; omega)

private lemma allPairsAvoidingNat_getElem {adj : ℕ → ℕ → Bool} :
    ∀ {ls : List (List ℕ)}, allPairsAvoidingNat adj ls = true →
      ∀ {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length), i < j →
        tailPairsAvoidingNat adj ls[i].tail ls[j].tail = true
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: xs, h, i, j, hi, hj, hij => by
    simp only [allPairsAvoidingNat, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' => exact listTailAvoidingNat_mem h.1 j' (by simp at hj ⊢; omega)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact allPairsAvoidingNat_getElem h.2 (by simp at hi ⊢; omega)
          (by simp at hj ⊢; omega) (by omega)

lemma degree_eq_natDegree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (u : Fin n) : G.degree u = natDegree n adj u.1 := by
  rw [← card_neighborFinset_eq_degree]
  dsimp only [natDegree]
  have hnd : ((List.range n).filter (adj u.1 ·)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro v hv
    rw [mem_neighborFinset] at hv
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨v.2, (hadj u.1 v.1 u.2 v.2).mpr hv⟩
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    exact ⟨⟨x, hx.1⟩, (mem_neighborFinset _ _ _).mpr ((hadj u.1 x u.2 hx.1).mp hx.2), rfl⟩

lemma isRegularOfDegree_of_natChecks {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hreg : (List.range n).all (fun u ↦ natDegree n adj u == d) = true) :
    G.IsRegularOfDegree d := fun u ↦ by
  rw [degree_eq_natDegree hadj u]
  have hu := List.all_eq_true.mp hreg u.1 (List.mem_range.mpr u.2)
  simpa only [beq_iff_eq] using hu

private lemma sum_natDegree_eq {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    simp

lemma card_edgeFinset_of_natChecks {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hsum : ((List.range n).map (natDegree n adj)).sum = 2 * m) :
    G.edgeFinset.card = m := by
  have h2 := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree_eq_natDegree hadj] at h2
  rw [← sum_natDegree_eq (natDegree n adj), hsum] at h2
  omega

private lemma walk_of_circuitOkNat {n m u0 : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hm_card : G.edgeFinset.card = m) (hu0 : u0 < n) {l : List ℕ}
    (hok : circuitOkNat n m adj u0 l = true) :
    ∃ w : G.Walk ⟨u0, hu0⟩ ⟨u0, hu0⟩,
      w.IsEulerian ∧ w.length = m ∧
      ∀ k (hk : k ≤ m), (w.getVert k).1 = l[k]'(by
        simp only [circuitOkNat, Bool.and_eq_true, beq_iff_eq] at hok; omega) := by
  simp only [circuitOkNat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hhead, hlast_l⟩, hlen⟩, hlt⟩, hchain⟩, hnd_nat⟩
  have hl_head : l[0]'(by omega) = u0 := by
    cases l with
    | nil => simp at hlen
    | cons a _ => simp only [List.head?_cons, Option.some.injEq] at hhead; exact hhead
  have hl_last : l[m]'(by omega) = u0 := by
    have hmem : l[m]'(by omega) ∈ l.getLast? := by
      have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff]
      rw [List.getLast_eq_getElem]
      congr 1; omega
    rw [hlast_l, Option.mem_some_iff] at hmem
    exact hmem.symm
  let u0' : Fin n := ⟨u0, hu0⟩
  let vs : List (Fin n) := List.ofFn fun i : Fin m ↦
    ⟨l[i.1 + 1]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hvs_len : vs.length = m := by simp [vs]
  have hwalk_adj : ∀ k (hk : k < vs.length),
      G.Adj ((u0' :: vs)[k]'(by simp; omega)) (vs[k]'hk) := fun k hk ↦ by
    have hk' : k < m := by omega
    have hhead_k : ((u0' :: vs)[k]'(by simp; omega)) =
        ⟨l[k]'(by omega), hlt _ (List.getElem_mem _)⟩ := by
      cases k with
      | zero => exact Fin.ext hl_head.symm
      | succ k' => simp [vs]
    have htail_k : vs[k]'hk = ⟨l[k + 1]'(by omega), hlt _ (List.getElem_mem _)⟩ := by
      simp [vs]
    rw [hhead_k, htail_k]
    exact (hadj _ _ _ _).mp (adjChainNat_getElem hchain k (by omega))
  have hlast_vs : vs.getLastD u0' = u0' := by
    cases m with
    | zero => simp [vs]
    | succ m' =>
      rw [list_getLastD_eq vs u0' (by simp [vs])]
      simp only [vs, List.length_ofFn, List.getElem_ofFn]
      exact Fin.ext (by
        have hidx : m' + 1 - 1 + 1 = m' + 1 := by omega
        simpa only [hidx] using hl_last)
  let w : G.Walk u0' u0' := (walkFromList vs u0' hwalk_adj).copy rfl hlast_vs
  have hw_len : w.length = m := by simp [w, hvs_len]
  have hw_vert : ∀ k (hk : k ≤ m), (w.getVert k).1 = l[k]'(by omega) := fun k hk ↦ by
    dsimp only [w]
    rw [Walk.getVert_copy, walkFromList_getVert u0' vs hwalk_adj k (hvs_len ▸ hk)]
    cases k with
    | zero => exact hl_head.symm
    | succ k' => simp [vs]
  have hw_nd : w.edges.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hi : i.1 < m := by rw [← hw_len, ← w.length_edges]; exact i.2
    have hj : j.1 < m := by rw [← hw_len, ← w.length_edges]; exact j.2
    have hei : w.edges[i.1]'i.2 = s(w.getVert i.1, w.getVert (i.1 + 1)) :=
      w.getElem_edges _
    have hej : w.edges[j.1]'j.2 = s(w.getVert j.1, w.getVert (j.1 + 1)) :=
      w.getElem_edges _
    rw [hij] at hei
    have hsym := hei.symm.trans hej
    rw [Sym2.eq_iff] at hsym
    have hpair : (l[i.1]'(by omega) = l[j.1]'(by omega) ∧
        l[i.1 + 1]'(by omega) = l[j.1 + 1]'(by omega)) ∨
        (l[i.1]'(by omega) = l[j.1 + 1]'(by omega) ∧
        l[i.1 + 1]'(by omega) = l[j.1]'(by omega)) := by
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hw_vert i.1 hi.le).symm.trans ((congrArg Fin.val h1).trans
          (hw_vert j.1 hj.le)), (hw_vert (i.1 + 1) hi).symm.trans ((congrArg Fin.val h2).trans
          (hw_vert (j.1 + 1) hj))⟩
      · right; exact ⟨(hw_vert i.1 hi.le).symm.trans ((congrArg Fin.val h1).trans
          (hw_vert (j.1 + 1) hj)), (hw_vert (i.1 + 1) hi).symm.trans ((congrArg Fin.val h2).trans
          (hw_vert j.1 hj.le))⟩
    have hed_eq : (edgesNat l)[i.1]'(by rw [edgesNat_length]; omega) =
        (edgesNat l)[j.1]'(by rw [edgesNat_length]; omega) := by
      rw [edgesNat_getElem i.1 (by omega), edgesNat_getElem j.1 (by omega), normEdgeNat_eq_iff]
      exact hpair
    have hnd_e := List.nodup_iff_injective_getElem.mp (listNodupNat_nodup hnd_nat)
    exact Fin.ext (congrArg (Fin.val : Fin (edgesNat l).length → ℕ)
      (@hnd_e ⟨i.1, by rw [edgesNat_length]; omega⟩
        ⟨j.1, by rw [edgesNat_length]; omega⟩ hed_eq))
  have htrail : w.IsTrail := ⟨hw_nd⟩
  have hfin_eq : htrail.edgesFinset = G.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      have he_w : e ∈ w.edges := by simpa using he
      exact mem_edgeFinset.mpr (w.edges_subset_edgeSet he_w)
    · rw [hm_card, Finset.card_mk, Multiset.coe_card, w.length_edges, hw_len]
  have heul : w.IsEulerian := htrail.isEulerian_of_forall_mem fun e he ↦ by
    have he_fin : e ∈ htrail.edgesFinset := hfin_eq ▸ mem_edgeFinset.mpr he
    simpa using he_fin
  exact ⟨w, heul, hw_len, hw_vert⟩

lemma eulerianGraph_of_natChecks {n m u0 : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hm_pos : 0 < m)
    (hdeg : (List.range n).all (fun u ↦ 0 < natDegree n adj u && natDegree n adj u % 2 == 0)
      = true)
    (hsum : ((List.range n).map (natDegree n adj)).sum = 2 * m)
    (hu0 : u0 < n) {l₀ : List ℕ} (hok : circuitOkNat n m adj u0 l₀ = true) :
    G.IsEulerianGraph ∧ G.edgeFinset.Nonempty ∧ G.edgeFinset.card = m := by
  have hm_card : G.edgeFinset.card = m := card_edgeFinset_of_natChecks hadj hsum
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (hm_card ▸ hm_pos)
  obtain ⟨w, heul, -, -⟩ := walk_of_circuitOkNat hadj hm_card hu0 hok
  have heven : ∀ v : Fin n, Even (G.degree v) := fun v ↦ by
    have hv := List.all_eq_true.mp hdeg v.1 (List.mem_range.mpr v.2)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    rw [degree_eq_natDegree hadj v, Nat.even_iff]
    exact hv.2
  have hpos_deg : ∀ v : Fin n, 0 < G.degree v := fun v ↦ by
    have hv := List.all_eq_true.mp hdeg v.1 (List.mem_range.mpr v.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [degree_eq_natDegree hadj v]
    exact hv.1
  have hconn : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨u0, hu0⟩⟩
    have hreach : ∀ v : Fin n, G.Reachable ⟨u0, hu0⟩ v := fun v ↦ by
      obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj v).mp (hpos_deg v)
      have hv_supp : v ∈ w.support :=
        heul.mem_support_of_not_isIsolated (fun hiso ↦ hiso x hx)
      exact w.reachable_of_mem_support w.start_mem_support hv_supp
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  exact ⟨isEulerianGraph_iff.mpr ⟨hconn, heven⟩, hne, hm_card⟩

lemma mutuallyAvoiding_of_natChecks {n m u0 : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hm_card : G.edgeFinset.card = m) (hu0 : u0 < n) (ls : List (List ℕ))
    (hcirc : ls.all (circuitOkNat n m adj u0) = true)
    (havoid : allPairsAvoidingNat adj ls = true) :
    ∃ C : Fin ls.length → G.Walk ⟨u0, hu0⟩ ⟨u0, hu0⟩, G.MutuallyAvoidingEulerian C := by
  have hwalk : ∀ i : Fin ls.length,
      ∃ w : G.Walk ⟨u0, hu0⟩ ⟨u0, hu0⟩,
        w.IsEulerian ∧ w.length = m ∧
        ∀ k (hk : k ≤ m), (w.getVert k).1 = ls[i.1][k]'(by
          have hok := List.all_eq_true.mp hcirc ls[i.1] (List.getElem_mem _)
          simp only [circuitOkNat, Bool.and_eq_true, beq_iff_eq] at hok; omega) := fun i ↦
    walk_of_circuitOkNat hadj hm_card hu0
      (List.all_eq_true.mp hcirc ls[i.1] (List.getElem_mem _))
  let C : Fin ls.length → G.Walk ⟨u0, hu0⟩ ⟨u0, hu0⟩ := fun i ↦ (hwalk i).choose
  refine ⟨C, fun i ↦ (hwalk i).choose_spec.1, fun i j hij ↦ ?_⟩
  wlog hlt : i.1 < j.1 with H
  · have hlt' : j.1 < i.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hij (Fin.ext h).symm)
    exact (H hadj hm_card hu0 ls hcirc havoid hwalk j i hij.symm hlt').symm
  have hli := (hwalk i).choose_spec.2.1
  have hlj := (hwalk j).choose_spec.2.1
  have hvi := (hwalk i).choose_spec.2.2
  have hvj := (hwalk j).choose_spec.2.2
  have htail := allPairsAvoidingNat_getElem havoid i.2 j.2 hlt
  obtain ⟨htlen, htp⟩ := tailPairsAvoidingNat_getElem _ _ htail
  have hoki := List.all_eq_true.mp hcirc ls[i.1] (List.getElem_mem _)
  simp only [circuitOkNat, Bool.and_eq_true, beq_iff_eq] at hoki
  have hli_len : ls[i.1].length = m + 1 := hoki.1.1.1.2
  have hokj := List.all_eq_true.mp hcirc ls[j.1] (List.getElem_mem _)
  simp only [circuitOkNat, Bool.and_eq_true, beq_iff_eq] at hokj
  have hlj_len : ls[j.1].length = m + 1 := hokj.1.1.1.2
  refine ⟨by rw [hli, hlj], fun t ht1 ht2 ↦ ?_⟩
  rw [hli] at ht2
  have ht_tail_len : t - 1 + 1 < ls[i.1].tail.length := by
    rw [List.length_tail, hli_len]; omega
  have hpair := htp (t - 1) ht_tail_len (by rw [← htlen]; exact ht_tail_len)
  have hgeti : ls[i.1].tail[t - 1]'(by omega) = ls[i.1][t]'(by omega) := by
    rw [List.getElem_tail]; congr 1; omega
  have hgetj : ls[j.1].tail[t - 1]'(by rw [← htlen]; omega) = ls[j.1][t]'(by omega) := by
    rw [List.getElem_tail]; congr 1; omega
  rw [hgeti, hgetj] at hpair
  have hci := hvi t ht2.le
  have hcj := hvj t ht2.le
  refine ⟨fun heq ↦ hpair.1 (hci.symm.trans ((congrArg Fin.val heq).trans hcj)), fun hG ↦ ?_⟩
  have hlt1 : ls[i.1][t]'(by omega) < n := by rw [← hci]; exact ((C i).getVert t).2
  have hlt2 : ls[j.1][t]'(by omega) < n := by rw [← hcj]; exact ((C j).getVert t).2
  have hadj_b : adj (ls[i.1][t]'(by omega)) (ls[j.1][t]'(by omega)) = true :=
    (hadj _ _ hlt1 hlt2).mpr (by
      have hfin1 : (⟨ls[i.1][t]'(by omega), hlt1⟩ : Fin n) = (C i).getVert t := Fin.ext hci.symm
      have hfin2 : (⟨ls[j.1][t]'(by omega), hlt2⟩ : Fin n) = (C j).getVert t := Fin.ext hcj.symm
      rw [hfin1, hfin2]; exact hG)
  rw [hpair.2] at hadj_b
  exact Bool.noConfusion hadj_b

private lemma iso_of_isAutNat {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    {p : List ℕ} (haut : isAutNat n adj p = true) :
    ∃ φ : G ≃g G, ∀ u : Fin n, (φ u).1 = p.getD u.1 n := by
  simp only [isAutNat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at haut
  rcases haut with ⟨⟨⟨_, _⟩, hbij⟩, hadj_p⟩
  let f : Fin n → Fin n := fun u ↦ ⟨p.getD u.1 n, (hbij u.1 (List.mem_range.mpr u.2)).1.1.1⟩
  let g : Fin n → Fin n := fun v ↦
    ⟨(invPermNat n p).getD v.1 n, (hbij v.1 (List.mem_range.mpr v.2)).1.1.2⟩
  let e : Fin n ≃ Fin n :=
    { toFun := f
      invFun := g
      left_inv := fun u ↦ Fin.ext (hbij u.1 (List.mem_range.mpr u.2)).1.2
      right_inv := fun v ↦ Fin.ext (hbij v.1 (List.mem_range.mpr v.2)).2 }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩, fun u ↦ rfl⟩
  have huv := hadj_p u.1 (List.mem_range.mpr u.2) v.1 (List.mem_range.mpr v.2)
  change (G.Adj (f u) (f v) ↔ G.Adj u v)
  rw [← hadj (f u).1 (f v).1 (f u).2 (f v).2, ← hadj u.1 v.1 u.2 v.2]
  simp only [f, ← huv]

lemma vertexAvoidanceIndex_eq_of_autsCoverTargetsNat {n u0 : ℕ} {G : SimpleGraph (Fin n)}
    {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (hu0 : u0 < n) {targets : List ℕ} {auts : List (List ℕ)}
    (hcov : autsCoverTargetsNat n u0 adj targets auts = true) :
    ∀ v : Fin n, v.1 ∈ targets → G.vertexAvoidanceIndex v = G.vertexAvoidanceIndex ⟨u0, hu0⟩ := by
  simp only [autsCoverTargetsNat, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov
  intro v hv
  obtain ⟨p, hp_mem, hp_img⟩ := hcov.2 v.1 hv
  obtain ⟨φ, hφ⟩ := iso_of_isAutNat hadj (hcov.1 p hp_mem)
  have hφu : φ ⟨u0, hu0⟩ = v := Fin.ext ((hφ ⟨u0, hu0⟩).trans hp_img)
  rw [← hφu, φ.vertexAvoidanceIndex_eq ⟨u0, hu0⟩]

end NatGraphChecks

/-! ### Crown Graphs $K^*_{2r+1,2r+1}$ (`Eulerian.tex:799-825`) -/

section CrownAvoidance

/-- For odd `p ≥ 3`, the crown graph `crownGraph p` (`K^*_{p,p}`) is Eulerian. -/
theorem crownGraph_isEulerianGraph {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    (crownGraph p).IsEulerianGraph := by
  have : NeZero p := ⟨by omega⟩
  have : Nonempty (Fin 2 × Fin p) := ⟨(0, 0)⟩
  have hconn : (crownGraph p).Connected := by
    have hreach_same : ∀ a b : Fin p, (crownGraph p).Reachable (0, a) (0, b) := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; exact Reachable.refl _
      · have hex : ∃ c : Fin p, c ≠ a ∧ c ≠ b := by
          have hcard : (Finset.univ \ ({a, b} : Finset (Fin p))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            have hle : ({a, b} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨c, hc⟩ := hcard
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hc
          exact ⟨c, hc.1, hc.2⟩
        obtain ⟨c, hca, hcb⟩ := hex
        have h0a : (crownGraph p).Adj (0, a) (1, c) := ⟨Fin.zero_ne_one, hca.symm⟩
        have h1c : (crownGraph p).Adj (1, c) (0, b) := ⟨Fin.zero_ne_one.symm, hcb⟩
        exact h0a.reachable.trans h1c.reachable
    have hreach0 : ∀ v : Fin 2 × Fin p, (crownGraph p).Reachable (0, 0) v := fun ⟨s, b⟩ ↦ by
      fin_cases s
      · exact hreach_same 0 b
      · have hex : ∃ c : Fin p, c ≠ b := by
          have hcard : (Finset.univ.erase b : Finset (Fin p)).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨c, hc⟩ := hcard
          exact ⟨c, Finset.ne_of_mem_erase hc⟩
        obtain ⟨c, hcb⟩ := hex
        exact (hreach_same 0 c).trans
          (show (crownGraph p).Adj (0, c) (1, b) from ⟨Fin.zero_ne_one, hcb⟩).reachable
    exact Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
  refine isEulerianGraph_iff.mpr ⟨hconn, fun v ↦ ?_⟩
  rw [degree_crownGraph]
  obtain ⟨m, rfl⟩ := hodd
  exact ⟨m, by omega⟩

private lemma crownGraph_vertex_transitive (p : ℕ) :
    ∀ u v : Fin 2 × Fin p, ∃ φ : crownGraph p ≃g crownGraph p, φ u = v := fun u v ↦ by
  refine ⟨⟨Equiv.prodCongr (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2), fun {x y} ↦ ?_⟩,
    by simp [Prod.ext_iff]⟩
  simp [(Equiv.swap u.1 v.1).injective.eq_iff, (Equiv.swap u.2 v.2).injective.eq_iff]

/-- Upper bound (`lem:avbounds(i)`): for odd `p ≥ 3`, `(crownGraph p).avoidanceIndex ≤ p - 1`. -/
theorem crownGraph_avoidanceIndex_le {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    (crownGraph p).avoidanceIndex ≤ p - 1 := by
  have : NeZero p := ⟨by omega⟩
  have heul := crownGraph_isEulerianGraph hp hodd
  have hne : (crownGraph p).edgeFinset.Nonempty := by
    refine ⟨s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)), ?_⟩
    rw [mem_edgeFinset, mem_edgeSet]
    simp [Fin.ext_iff]
  have hle := avoidanceIndex_le_minDegree heul hne
  rwa [(isRegularOfDegree_crownGraph p).minDegree_eq] at hle

/-- Equivalence between `Fin 2 × Fin p` and `Fin (2 * p)` matching the paper's `0,2,...,2p-2`
and `1,3,...,2p-1` numbering with deleted matching `i ↔ i + p`. -/
private def crownFinEquiv (p : ℕ) (hp : 1 ≤ p) (hodd : Odd p) :
    Fin 2 × Fin p ≃ Fin (2 * p) where
  toFun u := ⟨(2 * u.2.1 + u.1.1 * p) % (2 * p), Nat.mod_lt _ (by omega)⟩
  invFun v :=
    (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(if v.1 % 2 = 0 then v.1 else (v.1 + p) % (2 * p)) / 2, by
       have hv : v.1 < 2 * p := v.2
       have hvp : (v.1 + p) % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
       split_ifs <;> omega⟩)
  left_inv u := by
    rcases u with ⟨a, b⟩
    have ha : a.1 < 2 := a.2
    have hb : b.1 < p := b.2
    obtain ⟨m, hm⟩ := hodd
    apply Prod.ext <;> apply Fin.ext
    · fin_cases a
      · simp only [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega : 2 * b.1 < 2 * p)]
        omega
      · simp only [one_mul]
        have hev : (2 * b.1 + p) % (2 * p) % 2 = (2 * b.1 + p) % 2 :=
          Nat.mod_mod_of_dvd _ ⟨p, rfl⟩
        rw [hev]; omega
    · fin_cases a
      · simp only [zero_mul, add_zero, Nat.mod_eq_of_lt (by omega : 2 * b.1 < 2 * p)]
        have hz : (2 * b.1) % 2 = 0 := by omega
        simp only [hz, ↓reduceIte]
        omega
      · simp only [one_mul]
        have hev : (2 * b.1 + p) % (2 * p) % 2 = 1 := by
          rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
        simp only [hev, Nat.one_ne_zero, ↓reduceIte]
        have hadd : ((2 * b.1 + p) % (2 * p) + p) % (2 * p) = 2 * b.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show 2 * b.1 + p + p = 2 * b.1 + 2 * p by ring,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hadd]; omega
  right_inv v := by
    apply Fin.ext
    obtain ⟨m, hm⟩ := hodd
    have hv : v.1 < 2 * p := v.2
    dsimp only
    by_cases hev : v.1 % 2 = 0
    · simp only [hev, ↓reduceIte, zero_mul, add_zero]
      rw [show 2 * (v.1 / 2) = v.1 by omega, Nat.mod_eq_of_lt hv]
    · have h1 : v.1 % 2 = 1 := by omega
      simp only [h1, Nat.one_ne_zero, ↓reduceIte, one_mul]
      have hev2 : (v.1 + p) % (2 * p) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
      rw [show 2 * ((v.1 + p) % (2 * p) / 2) = (v.1 + p) % (2 * p) by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v.1 + p + p = v.1 + 2 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private def crownNatAdj (p u v : ℕ) : Bool :=
  u % 2 != v % 2 && (u + p) % (2 * p) != v

private lemma crownFinEquiv_adj {p : ℕ} (hp : 1 ≤ p) (hodd : Odd p) (u v : ℕ)
    (hu : u < 2 * p) (hv : v < 2 * p) :
    crownNatAdj p u v = true ↔
      (crownGraph p).Adj ((crownFinEquiv p hp hodd).symm ⟨u, hu⟩)
        ((crownFinEquiv p hp hodd).symm ⟨v, hv⟩) := by
  obtain ⟨m, hm⟩ := hodd
  simp only [crownNatAdj, Bool.and_eq_true, bne_iff_ne, crownGraph_adj, ne_eq, Fin.ext_iff,
    crownFinEquiv, Equiv.coe_fn_symm_mk]
  rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
  · simp [hu0, hv0]
  · simp only [hu0, hv1, Nat.zero_ne_one, not_false_eq_true, true_and, Nat.one_ne_zero,
      ↓reduceIte]
    constructor
    · intro hne hdiv
      apply hne
      have hv_ev : (v + p) % (2 * p) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
      have hvp : (v + p) % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
      have hsame : u = (v + p) % (2 * p) := by omega
      rw [hsame, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v + p + p = v + 2 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    · intro hdiv hup
      apply hdiv
      rw [← hup, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show u + p + p = u + 2 * p by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · simp only [hu1, hv0, Nat.one_ne_zero, not_false_eq_true, true_and, ↓reduceIte]
    constructor
    · intro hne hdiv
      apply hne
      have hu_ev : (u + p) % (2 * p) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨p, rfl⟩]; omega
      have hup : (u + p) % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
      omega
    · intro hdiv hup
      apply hdiv
      rw [← hup]
  · simp [hu1, hv1]

private lemma crownGraph_avoidanceIndex_ge_of_natLists (p : ℕ) (hp : 3 ≤ p) (hodd : Odd p)
    (ls : List (List ℕ))
    (hcirc : ls.all (circuitOkNat (2 * p) (p * (p - 1)) (crownNatAdj p) 0) = true)
    (havoid : allPairsAvoidingNat (crownNatAdj p) ls = true) :
    ls.length ≤ (crownGraph p).avoidanceIndex := by
  have : NeZero p := ⟨by omega⟩
  let e := crownFinEquiv p (by omega) hodd
  let Gp : SimpleGraph (Fin (2 * p)) := (crownGraph p).map e.toEmbedding
  let _instDec : DecidableRel Gp.Adj := fun u v ↦
    decidable_of_bool (crownNatAdj p u.1 v.1) (by
      have heq := crownFinEquiv_adj (by omega : 1 ≤ p) hodd u.1 v.1 u.2 v.2
      change crownNatAdj p u.1 v.1 = true ↔ (crownGraph p).Adj (e.symm u) (e.symm v) at heq
      rw [heq]
      constructor
      · intro h
        exact ⟨fun huv ↦ h.ne (congrArg e.symm huv), e.symm u, e.symm v, h,
          e.apply_symm_apply u, e.apply_symm_apply v⟩
      · rintro ⟨-, a, b, hab, rfl, rfl⟩
        simpa [e] using hab)
  have hadj_Gp : ∀ u v (hu : u < 2 * p) (hv : v < 2 * p),
      crownNatAdj p u v = true ↔ Gp.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun u v hu hv ↦ by
    have heq := crownFinEquiv_adj (by omega : 1 ≤ p) hodd u v hu hv
    change crownNatAdj p u v = true ↔
      (crownGraph p).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) at heq
    rw [heq]
    constructor
    · intro h
      exact ⟨fun huv ↦ h.ne (congrArg e.symm huv), _, _, h,
        e.apply_symm_apply _, e.apply_symm_apply _⟩
    · rintro ⟨-, a, b, hab, ha, hb⟩
      have ha' := congrArg e.symm ha
      have hb' := congrArg e.symm hb
      simp only [Equiv.toEmbedding_apply, e.symm_apply_apply] at ha' hb'
      rwa [← ha', ← hb']
  let φ : crownGraph p ≃g Gp :=
    ⟨e, fun {u v} ↦ ⟨by
      rintro ⟨-, a, b, hab, ha, hb⟩
      rw [e.injective ha, e.injective hb] at hab; exact hab,
      fun h ↦ ⟨e.injective.ne h.ne, u, v, h, rfl, rfl⟩⟩⟩
  have heul_c : (crownGraph p).IsEulerianGraph := crownGraph_isEulerianGraph hp hodd
  have heul_G : Gp.IsEulerianGraph := φ.isEulerianGraph_iff.mp heul_c
  have hcard_c : (crownGraph p).edgeFinset.card = p * (p - 1) := by
    simpa [Nat.choose_two_right] using card_edgeFinset_crownMultipartiteGraph 2 p
  have hcard_G : Gp.edgeFinset.card = p * (p - 1) := by
    have h2 := Gp.sum_degrees_eq_twice_card_edges
    have h2c := (crownGraph p).sum_degrees_eq_twice_card_edges
    have hdeg_eq : ∀ u : Fin 2 × Fin p, Gp.degree (e u) = (crownGraph p).degree u := fun u ↦ by
      change Gp.degree (φ u) = (crownGraph p).degree u
      rw [← Gp.ncard_neighborSet, ← (crownGraph p).ncard_neighborSet, ← φ.image_neighborSet]
      exact Set.ncard_image_of_injective _ φ.injective
    have hsum : ∑ v : Fin (2 * p), Gp.degree v =
        ∑ u : Fin 2 × Fin p, (crownGraph p).degree u := by
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun u _ ↦ hdeg_eq u
    rw [hsum, h2c, hcard_c] at h2
    omega
  have hne_G : Gp.edgeFinset.Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [hcard_G]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨C, hC⟩ := mutuallyAvoiding_of_natChecks hadj_Gp hcard_G (by omega : 0 < 2 * p) ls
    hcirc havoid
  have hlb_G : ls.length ≤ Gp.vertexAvoidanceIndex ⟨0, by omega⟩ :=
    hC.card_le_vertexAvoidanceIndex hne_G
  have hvt_c : (crownGraph p).avoidanceIndex = (crownGraph p).vertexAvoidanceIndex (0, 0) :=
    avoidanceIndex_eq_vertexAvoidanceIndex_of_iso (crownGraph_vertex_transitive p) (0, 0)
  have he0 : φ (0, 0) = ⟨0, by omega⟩ := by
    apply Fin.ext; simp [φ, e, crownFinEquiv]
  rw [hvt_c, ← φ.vertexAvoidanceIndex_eq (0, 0), he0]
  exact hlb_G

private def crown5Circuits : List (List ℕ) :=
  [[0, 1, 4, 3, 0, 7, 8, 9, 6, 5, 8, 1, 2, 5, 4, 7, 6, 3, 2, 9, 0],
   [0, 9, 8, 7, 6, 9, 2, 1, 0, 3, 2, 5, 4, 3, 6, 5, 8, 1, 4, 7, 0],
   [0, 3, 2, 1, 4, 5, 6, 3, 4, 7, 6, 9, 0, 7, 8, 9, 2, 5, 8, 1, 0],
   [0, 7, 6, 5, 2, 3, 4, 5, 8, 1, 4, 7, 8, 9, 2, 1, 0, 9, 6, 3, 0]]

private def crown7Circuits : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 0, 3, 6, 9, 12, 11, 10, 7, 6, 5, 4, 9,
    0, 11, 2, 13, 8, 3, 12, 13, 4, 1, 6, 11, 8, 5, 2, 7, 12, 1, 10, 5, 0],
   [0, 13, 12, 7, 8, 9, 10, 7, 6, 5, 4, 7, 2, 3, 4, 1, 2, 5, 0, 1, 12, 3,
    8, 13, 10, 1, 6, 11, 8, 5, 10, 11, 12, 9, 0, 3, 6, 9, 4, 13, 2, 11, 0],
   [0, 3, 4, 1, 2, 3, 6, 5, 4, 9, 10, 1, 12, 13, 2, 7, 6, 11, 10, 13, 0, 1,
    6, 9, 12, 11, 0, 5, 10, 7, 12, 3, 8, 7, 4, 13, 8, 5, 2, 11, 8, 9, 0],
   [0, 11, 10, 5, 6, 11, 12, 13, 2, 3, 6, 9, 10, 7, 8, 9, 12, 1, 2, 11, 8, 13,
    10, 1, 0, 5, 2, 7, 4, 3, 0, 9, 4, 1, 6, 7, 12, 3, 8, 5, 4, 13, 0],
   [0, 5, 6, 9, 10, 13, 2, 1, 12, 11, 8, 5, 4, 1, 6, 3, 8, 13, 4, 7, 6, 11,
    2, 3, 4, 9, 12, 13, 0, 9, 8, 7, 2, 5, 10, 11, 0, 1, 10, 7, 12, 3, 0],
   [0, 9, 8, 11, 12, 1, 4, 3, 8, 7, 12, 13, 8, 5, 10, 13, 4, 9, 12, 3, 2, 7,
    4, 5, 6, 7, 10, 9, 6, 11, 2, 5, 0, 13, 2, 1, 10, 11, 0, 3, 6, 1, 0]]

/-- Crown graph $K^*_{5,5}$ (`Eulerian.tex:801-810`) has avoidance index `4`. -/
theorem avoidanceIndex_crownGraph_five : (crownGraph 5).avoidanceIndex = 4 := by
  refine le_antisymm (crownGraph_avoidanceIndex_le (by omega) (by decide)) ?_
  exact crownGraph_avoidanceIndex_ge_of_natLists 5 (by omega) (by decide) crown5Circuits
    (by decide) (by decide)

/-- Crown graph $K^*_{5,5}$ (`Eulerian.tex:801-810`) is 4-saturated. -/
theorem isSaturatedEulerian_crownGraph_five : (crownGraph 5).IsSaturatedEulerian 4 := by
  refine ⟨isRegularOfDegree_crownGraph 5, crownGraph_isEulerianGraph (by omega) (by decide),
    ?_, avoidanceIndex_crownGraph_five⟩
  exact ⟨s((0, 0), (1, 1)), by rw [mem_edgeFinset, mem_edgeSet]; simp⟩

/-- Crown graph $K^*_{7,7}$ (`Eulerian.tex:811-825`) has avoidance index `6`. -/
theorem avoidanceIndex_crownGraph_seven : (crownGraph 7).avoidanceIndex = 6 := by
  refine le_antisymm (crownGraph_avoidanceIndex_le (by omega) (by decide)) ?_
  exact crownGraph_avoidanceIndex_ge_of_natLists 7 (by omega) (by decide) crown7Circuits
    (by decide) (by decide)

/-- Crown graph $K^*_{7,7}$ (`Eulerian.tex:811-825`) is 6-saturated. -/
theorem isSaturatedEulerian_crownGraph_seven : (crownGraph 7).IsSaturatedEulerian 6 := by
  refine ⟨isRegularOfDegree_crownGraph 7, crownGraph_isEulerianGraph (by omega) (by decide),
    ?_, avoidanceIndex_crownGraph_seven⟩
  exact ⟨s((0, 0), (1, 1)), by rw [mem_edgeFinset, mem_edgeSet]; simp⟩

end CrownAvoidance

/-! ### Order-12 and Order-13 Saturated Witnesses & `fig:n12ind1` (`Eulerian.tex:852-870`) -/

section SaturatedOrder12And13

/-- Local decidability instance for `k66MinusC8C4.Adj`. -/
local instance instDecK66mAdj : DecidableRel k66MinusC8C4.Adj := by
  change DecidableRel (graphFromPairs 12 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Local decidability instance for `order12FourRegInd1.Adj`. -/
local instance instDecOrder12Ind1Adj : DecidableRel order12FourRegInd1.Adj := by
  change DecidableRel (graphFromPairs 12 _).Adj
  exact instDecidableRelGraphFromPairsAdj _ _

/-- Local decidability instance for the `ZMod 12` circulant on `{1, 3}`. -/
local instance instDecZMod12Circ13Adj :
    DecidableRel (circulantGraph ({1, 3} : Set (ZMod 12))).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u - v = 1 ∨ u - v = 3 ∨ v - u = 1 ∨ v - u = 3))
    (by simp [circulantGraph_adj, or_assoc])

/-- Local decidability instance for the `ZMod 12` circulant on `{1, 5}`. -/
local instance instDecZMod12Circ15Adj :
    DecidableRel (circulantGraph ({1, 5} : Set (ZMod 12))).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u - v = 1 ∨ u - v = 5 ∨ v - u = 1 ∨ v - u = 5))
    (by simp [circulantGraph_adj, or_assoc])

/-- Local decidability instance for the `ZMod 6 × ZMod 2` Cayley graph on
`{(1, 0), (3, 0), (0, 1)}`. -/
local instance instDecZMod6ZMod2CircAdj :
    DecidableRel (circulantGraph ({(1, 0), (3, 0), (0, 1)} : Set (ZMod 6 × ZMod 2))).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u - v = (1, 0) ∨ u - v = (3, 0) ∨ u - v = (0, 1) ∨
      v - u = (1, 0) ∨ v - u = (3, 0) ∨ v - u = (0, 1)))
    (by simp [circulantGraph_adj, or_assoc])

/-- Local decidability instance for the `ZMod 13` circulant on `{1, 3}`. -/
local instance instDecZMod13Circ13Adj :
    DecidableRel (circulantGraph ({1, 3} : Set (ZMod 13))).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u - v = 1 ∨ u - v = 3 ∨ v - u = 1 ∨ v - u = 3))
    (by simp [circulantGraph_adj, or_assoc])

private def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y.1 : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt y.2])

private lemma saturated_circulant_of_natChecks {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] {s : Set V} [DecidableRel (circulantGraph s).Adj]
    {n d : ℕ} (m : ℕ) (e : V ≃ Fin n) {adj : ℕ → ℕ → Bool}
    (hadj0 : ∀ u v : Fin n, adj u.1 v.1 = true ↔ (circulantGraph s).Adj (e.symm u) (e.symm v))
    (hm_pos : 0 < m) (hn_pos : 0 < n) (he0 : e 0 = ⟨0, hn_pos⟩)
    (hreg_b : (List.range n).all (fun u ↦ natDegree n adj u == d) = true)
    (hdeg_b : (List.range n).all (fun u ↦ 0 < natDegree n adj u && natDegree n adj u % 2 == 0)
      = true)
    (hsum : ((List.range n).map (natDegree n adj)).sum = 2 * m)
    (ls : List (List ℕ)) (hlen : ls.length = d) (hd_pos : 0 < d)
    (hcirc : ls.all (circuitOkNat n m adj 0) = true)
    (havoid : allPairsAvoidingNat adj ls = true) :
    (circulantGraph s).IsSaturatedEulerian d := by
  let G0 := circulantGraph s
  let G : SimpleGraph (Fin n) := G0.map e.toEmbedding
  let _instDec : DecidableRel G.Adj := fun u v ↦
    decidable_of_bool (adj u.1 v.1) (by
      rw [hadj0 u v]
      exact ⟨fun h ↦ ⟨fun huv ↦ h.ne (congrArg e.symm huv), _, _, h,
          e.apply_symm_apply u, e.apply_symm_apply v⟩,
        by rintro ⟨-, a, b, hab, ha, hb⟩
           have ha' := congrArg e.symm ha
           have hb' := congrArg e.symm hb
           simp only [Equiv.toEmbedding_apply, e.symm_apply_apply] at ha' hb'
           rwa [← ha', ← hb']⟩)
  have hadj : ∀ u v (hu : u < n) (hv : v < n), adj u v = true ↔ G.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    fun u v hu hv ↦ by
      rw [hadj0 ⟨u, hu⟩ ⟨v, hv⟩]
      exact ⟨fun h ↦ ⟨fun huv ↦ h.ne (congrArg e.symm huv), _, _, h,
          e.apply_symm_apply _, e.apply_symm_apply _⟩,
        by rintro ⟨-, a, b, hab, ha, hb⟩
           have ha' := congrArg e.symm ha
           have hb' := congrArg e.symm hb
           simp only [Equiv.toEmbedding_apply, e.symm_apply_apply] at ha' hb'
           rwa [← ha', ← hb']⟩
  let φ : G0 ≃g G :=
    ⟨e, fun {u v} ↦ ⟨by
      rintro ⟨-, a, b, hab, ha, hb⟩
      rw [e.injective ha, e.injective hb] at hab; exact hab,
      fun h ↦ ⟨e.injective.ne h.ne, u, v, h, rfl, rfl⟩⟩⟩
  have hreg : G.IsRegularOfDegree d := isRegularOfDegree_of_natChecks hadj hreg_b
  have hls_pos : 0 < ls.length := hlen ▸ hd_pos
  have hok0 : circuitOkNat n m adj 0 (ls[0]'hls_pos) = true :=
    List.all_eq_true.mp hcirc _ (List.getElem_mem hls_pos)
  have heul_res := eulerianGraph_of_natChecks hadj hm_pos hdeg_b hsum hn_pos hok0
  obtain ⟨C, hC⟩ := mutuallyAvoiding_of_natChecks hadj heul_res.2.2 hn_pos ls hcirc havoid
  have hvt0 : G0.avoidanceIndex = G0.vertexAvoidanceIndex 0 :=
    avoidanceIndex_circulantGraph_eq_zero _
  have hlb0 : d ≤ G0.avoidanceIndex := by
    rw [hvt0, ← φ.vertexAvoidanceIndex_eq 0]
    change d ≤ G.vertexAvoidanceIndex (e 0)
    rw [he0, ← hlen]
    exact hC.card_le_vertexAvoidanceIndex heul_res.2.1
  have hreg0 : G0.IsRegularOfDegree d := fun u ↦ by
    have := hreg (φ u)
    change G.degree (φ u) = d at this
    rw [← G.ncard_neighborSet, ← φ.image_neighborSet,
      Set.ncard_image_of_injective _ φ.injective, G0.ncard_neighborSet] at this
    exact this
  have heul0 : G0.IsEulerianGraph := φ.isEulerianGraph_iff.mpr heul_res.1
  have hne0 : G0.edgeFinset.Nonempty := by
    obtain ⟨e1, he1⟩ := heul_res.2.1
    induction e1 using Sym2.ind with | _ a b =>
      refine ⟨s(φ.symm a, φ.symm b), ?_⟩
      rw [mem_edgeFinset, mem_edgeSet, ← φ.map_adj_iff]
      simpa only [φ.apply_symm_apply] using G.mem_edgeSet.mp (mem_edgeFinset.mp he1)
  have hub0 : G0.avoidanceIndex ≤ d := by
    simpa only [hreg0.minDegree_eq] using avoidanceIndex_le_minDegree heul0 hne0
  exact ⟨hreg0, heul0, hne0, le_antisymm hub0 hlb0⟩

private def k66mNatAdj (u v : ℕ) : Bool :=
  let es : List (ℕ × ℕ) :=
    [(0,6),(0,7),(0,8),(0,9),(1,6),(1,7),(1,8),(1,9),
     (2,6),(2,8),(2,10),(2,11),(3,6),(3,9),(3,10),(3,11),
     (4,7),(4,8),(4,10),(4,11),(5,7),(5,9),(5,10),(5,11)]
  u != v && (es.any (· == (u, v)) || es.any (· == (v, u)))

private lemma k66mNatAdj_fin_iff :
    ∀ u v : Fin 12, k66mNatAdj u.1 v.1 = true ↔ k66MinusC8C4.Adj u v := by decide

private lemma k66mNatAdj_iff (u v : ℕ) (hu : u < 12) (hv : v < 12) :
    k66mNatAdj u v = true ↔ k66MinusC8C4.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  k66mNatAdj_fin_iff ⟨u, hu⟩ ⟨v, hv⟩

private def k66mCircuits0 : List (List ℕ) :=
  [[0, 8, 2, 11, 3, 6, 2, 10, 3, 9, 0, 6, 1, 9, 5, 10, 4, 11, 5, 7, 1, 8, 4, 7, 0],
   [0, 6, 1, 7, 0, 8, 4, 7, 5, 11, 4, 10, 2, 11, 3, 9, 1, 8, 2, 6, 3, 10, 5, 9, 0],
   [0, 9, 3, 6, 2, 10, 3, 11, 2, 8, 1, 9, 5, 10, 4, 11, 5, 7, 4, 8, 0, 7, 1, 6, 0],
   [0, 7, 5, 10, 4, 7, 1, 9, 0, 6, 3, 11, 4, 8, 1, 6, 2, 10, 3, 9, 5, 11, 2, 8, 0]]

private def k66mCircuits2 : List (List ℕ) :=
  [[2, 10, 3, 11, 2, 8, 1, 6, 3, 9, 1, 7, 4, 11, 5, 10, 4, 8, 0, 9, 5, 7, 0, 6, 2],
   [2, 8, 0, 6, 1, 7, 0, 9, 1, 8, 4, 11, 2, 6, 3, 9, 5, 7, 4, 10, 3, 11, 5, 10, 2],
   [2, 6, 1, 7, 5, 10, 2, 8, 4, 7, 0, 8, 1, 9, 0, 6, 3, 9, 5, 11, 4, 10, 3, 11, 2],
   [2, 11, 5, 10, 4, 11, 3, 10, 2, 6, 3, 9, 5, 7, 4, 8, 0, 6, 1, 7, 0, 9, 1, 8, 2]]

private def k66mAuts0 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [10, 11, 6, 8, 9, 7, 2, 5, 3, 4, 0, 1],
   [11, 10, 6, 8, 9, 7, 2, 5, 3, 4, 0, 1]]

private def k66mAuts2 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11],
   [0, 1, 4, 2, 5, 3, 8, 9, 7, 6, 10, 11],
   [0, 1, 5, 3, 4, 2, 9, 8, 7, 6, 10, 11],
   [10, 11, 6, 8, 9, 7, 2, 5, 3, 4, 0, 1],
   [10, 11, 7, 8, 9, 6, 4, 3, 5, 2, 0, 1],
   [10, 11, 8, 6, 7, 9, 2, 5, 4, 3, 0, 1],
   [10, 11, 9, 6, 7, 8, 3, 4, 5, 2, 0, 1]]

/-- `k66MinusC8C4` (`fig:n12ind4`, `Eulerian.tex:852-859`) is 4-saturated Eulerian. -/
theorem k66MinusC8C4_isSaturatedEulerian : k66MinusC8C4.IsSaturatedEulerian 4 := by
  have hreg : k66MinusC8C4.IsRegularOfDegree 4 :=
    isRegularOfDegree_of_natChecks k66mNatAdj_iff
      (by decide : (List.range 12).all (fun u ↦ natDegree 12 k66mNatAdj u == 4) = true)
  have heul_res := eulerianGraph_of_natChecks k66mNatAdj_iff (by omega : 0 < 24)
    (by decide) (by decide) (by omega : 0 < 12)
    (by decide : circuitOkNat 12 24 k66mNatAdj 0 k66mCircuits0[0]! = true)
  have heul := heul_res.1
  have hne := heul_res.2.1
  have hcard := heul_res.2.2
  obtain ⟨C0, hC0⟩ := mutuallyAvoiding_of_natChecks k66mNatAdj_iff hcard (by decide : 0 < 12)
    k66mCircuits0 (by decide) (by decide)
  obtain ⟨C2, hC2⟩ := mutuallyAvoiding_of_natChecks k66mNatAdj_iff hcard (by decide : 2 < 12)
    k66mCircuits2 (by decide) (by decide)
  have h4_0 : 4 ≤ k66MinusC8C4.vertexAvoidanceIndex 0 := hC0.card_le_vertexAvoidanceIndex hne
  have h4_2 : 4 ≤ k66MinusC8C4.vertexAvoidanceIndex 2 := hC2.card_le_vertexAvoidanceIndex hne
  have hcov0 := vertexAvoidanceIndex_eq_of_autsCoverTargetsNat k66mNatAdj_iff (by omega : 0 < 12)
    (by decide : autsCoverTargetsNat 12 0 k66mNatAdj [0, 1, 10, 11] k66mAuts0 = true)
  have hcov2 := vertexAvoidanceIndex_eq_of_autsCoverTargetsNat k66mNatAdj_iff (by omega : 2 < 12)
    (by decide : autsCoverTargetsNat 12 2 k66mNatAdj [2, 3, 4, 5, 6, 7, 8, 9] k66mAuts2 = true)
  have hlb : 4 ≤ k66MinusC8C4.avoidanceIndex := by
    rw [le_avoidanceIndex_iff]
    intro v
    have hmem : v.1 ∈ [0, 1, 10, 11] ∨ v.1 ∈ [2, 3, 4, 5, 6, 7, 8, 9] := by
      fin_cases v <;> decide
    rcases hmem with hv0 | hv2
    · rw [hcov0 v hv0]; exact h4_0
    · rw [hcov2 v hv2]; exact h4_2
  have hub : k66MinusC8C4.avoidanceIndex ≤ 4 := by
    simpa only [hreg.minDegree_eq] using avoidanceIndex_le_minDegree heul hne
  exact ⟨hreg, heul, hne, le_antisymm hub hlb⟩

/-- `k66MinusC8C4` (`fig:n12ind4`) is bipartite. -/
theorem k66MinusC8C4_isBipartite : k66MinusC8C4.IsBipartite :=
  ⟨Coloring.mk (fun v ↦ if v.1 < 6 then 0 else 1) (by decide)⟩

/-- `k66MinusC8C4` (`fig:n12ind4`, `Eulerian.tex:852`) is not vertex-transitive (and hence not a
Cayley graph): `0` and `1` share the exact same neighborhood, whereas `2` has no distinct twin. -/
theorem k66MinusC8C4_not_vertexTransitive :
    ¬ ∀ u v : Fin 12, ∃ φ : k66MinusC8C4 ≃g k66MinusC8C4, φ u = v := by
  intro hvt
  obtain ⟨φ, hφ0⟩ := hvt 0 2
  have hne : φ 1 ≠ 2 := hφ0 ▸ φ.injective.ne (by decide : (1 : Fin 12) ≠ 0)
  have h01 : ∀ v : Fin 12, k66MinusC8C4.Adj 0 v ↔ k66MinusC8C4.Adj 1 v := by decide
  have hadj_twin : ∀ w : Fin 12, k66MinusC8C4.Adj 2 w ↔ k66MinusC8C4.Adj (φ 1) w := fun w ↦ by
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [← hφ0, φ.map_adj_iff, φ.map_adj_iff]
    exact h01 v
  have hno :
      ¬ ∃ x : Fin 12, x ≠ 2 ∧ ∀ w : Fin 12, k66MinusC8C4.Adj 2 w ↔ k66MinusC8C4.Adj x w := by
    decide
  exact hno ⟨φ 1, hne, hadj_twin⟩

private def zmod12CircNatAdj (s : List ℕ) (u v : ℕ) : Bool :=
  u != v && s.any fun d ↦ (u + d) % 12 == v || (v + d) % 12 == u

private lemma zmod12Circ_1_3_fin_iff :
    ∀ u v : Fin 12, zmod12CircNatAdj [1, 3] u.1 v.1 = true ↔
      (circulantGraph ({1, 3} : Set (ZMod 12))).Adj
        ((zmodFinEquiv 12).symm u) ((zmodFinEquiv 12).symm v) := by decide

private lemma zmod12Circ_1_5_fin_iff :
    ∀ u v : Fin 12, zmod12CircNatAdj [1, 5] u.1 v.1 = true ↔
      (circulantGraph ({1, 5} : Set (ZMod 12))).Adj
        ((zmodFinEquiv 12).symm u) ((zmodFinEquiv 12).symm v) := by decide

private def zmod12_13_Circuits : List (List ℕ) :=
  [[0, 9, 10, 11, 0, 1, 10, 7, 4, 1, 2, 11, 8, 9, 6, 7, 8, 5, 2, 3, 6, 5, 4, 3, 0],
   [0, 11, 2, 5, 6, 7, 4, 5, 8, 11, 10, 1, 2, 3, 0, 1, 4, 3, 6, 9, 10, 7, 8, 9, 0],
   [0, 1, 4, 3, 2, 5, 6, 3, 0, 9, 6, 7, 4, 5, 8, 9, 10, 7, 8, 11, 2, 1, 10, 11, 0],
   [0, 3, 6, 9, 8, 11, 0, 9, 10, 7, 8, 5, 6, 7, 4, 5, 2, 11, 10, 1, 4, 3, 2, 1, 0]]

private def zmod12_15_Circuits : List (List ℕ) :=
  [[0, 7, 8, 9, 10, 3, 8, 1, 2, 9, 4, 3, 2, 7, 6, 1, 0, 5, 10, 11, 4, 5, 6, 11, 0],
   [0, 1, 2, 7, 0, 11, 4, 9, 10, 11, 6, 7, 8, 9, 2, 3, 8, 1, 6, 5, 10, 3, 4, 5, 0],
   [0, 11, 10, 3, 8, 7, 0, 5, 6, 7, 2, 1, 6, 11, 4, 5, 10, 9, 4, 3, 2, 9, 8, 1, 0],
   [0, 5, 4, 11, 6, 5, 10, 11, 0, 1, 8, 9, 4, 3, 10, 9, 2, 3, 8, 7, 6, 1, 2, 7, 0]]

/-- The circulant graph on `ZMod 12` with generating set `{1, 3}` (`Eulerian.tex:852`) is
4-saturated Eulerian. -/
theorem circulant_zmod12_1_3_isSaturatedEulerian :
    (circulantGraph ({1, 3} : Set (ZMod 12))).IsSaturatedEulerian 4 :=
  saturated_circulant_of_natChecks 24 (zmodFinEquiv 12) zmod12Circ_1_3_fin_iff
    (by decide) (by decide) (by apply Fin.ext; rfl)
    (by decide) (by decide) (by decide) zmod12_13_Circuits rfl (by decide) (by decide) (by decide)

/-- The circulant graph on `ZMod 12` with generating set `{1, 5}` (`Eulerian.tex:852`) is
4-saturated Eulerian. -/
theorem circulant_zmod12_1_5_isSaturatedEulerian :
    (circulantGraph ({1, 5} : Set (ZMod 12))).IsSaturatedEulerian 4 :=
  saturated_circulant_of_natChecks 24 (zmodFinEquiv 12) zmod12Circ_1_5_fin_iff
    (by decide) (by decide) (by apply Fin.ext; rfl)
    (by decide) (by decide) (by decide) zmod12_15_Circuits rfl (by decide) (by decide) (by decide)

private def z6xz2Equiv : ZMod 6 × ZMod 2 ≃ Fin 12 where
  toFun p := ⟨2 * p.1.val + p.2.val, by have h1 := p.1.val_lt; have h2 := p.2.val_lt; omega⟩
  invFun x := (⟨x.1 / 2, Nat.div_lt_of_lt_mul x.2⟩, ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv x := by fin_cases x <;> decide

private def z6xz2NatAdj (u v : ℕ) : Bool :=
  let ua := u / 2; let ub := u % 2
  let va := v / 2; let vb := v % 2
  u != v && (((va == (ua + 1) % 6 || ua == (va + 1) % 6 || va == (ua + 3) % 6) && ub == vb) ||
    (ua == va && ub != vb))

private def z6xz2Circuits : List (List ℕ) :=
  [[0, 10, 4, 6, 0, 2, 4, 5, 7, 6, 8, 10, 11, 5, 3, 2, 8, 9, 7, 1, 11, 9, 3, 1, 0],
   [0, 2, 8, 9, 3, 5, 7, 9, 11, 5, 4, 2, 3, 1, 11, 10, 4, 6, 8, 10, 0, 1, 7, 6, 0],
   [0, 6, 7, 1, 11, 10, 0, 1, 3, 9, 7, 5, 4, 6, 8, 9, 11, 5, 3, 2, 4, 10, 8, 2, 0],
   [0, 1, 3, 5, 4, 6, 8, 10, 4, 2, 3, 9, 8, 2, 0, 6, 7, 1, 11, 9, 7, 5, 11, 10, 0]]

private lemma z6xz2NatAdj_fin_iff :
    ∀ u v : Fin 12, z6xz2NatAdj u.1 v.1 = true ↔
      (circulantGraph ({(1, 0), (3, 0), (0, 1)} : Set (ZMod 6 × ZMod 2))).Adj
        (z6xz2Equiv.symm u) (z6xz2Equiv.symm v) := by decide

/-- The Cayley graph on `ZMod 6 × ZMod 2` with generating set `{(1, 0), (3, 0), (0, 1)}`
(`Eulerian.tex:852`) is 4-saturated Eulerian. -/
theorem cayley_zmod6_zmod2_isSaturatedEulerian :
    (circulantGraph ({(1, 0), (3, 0), (0, 1)} : Set (ZMod 6 × ZMod 2))).IsSaturatedEulerian 4 :=
  saturated_circulant_of_natChecks 24 z6xz2Equiv z6xz2NatAdj_fin_iff
    (by decide) (by decide) (by apply Fin.ext; rfl)
    (by decide) (by decide) (by decide) z6xz2Circuits rfl (by decide) (by decide) (by decide)

/-- All three order-12 Cayley saturated graphs (`Eulerian.tex:852-861`) are bipartite. -/
theorem order12_cayley_saturated_isBipartite :
    (circulantGraph ({1, 3} : Set (ZMod 12))).IsBipartite ∧
    (circulantGraph ({1, 5} : Set (ZMod 12))).IsBipartite ∧
    (circulantGraph ({(1, 0), (3, 0), (0, 1)} : Set (ZMod 6 × ZMod 2))).IsBipartite :=
  ⟨⟨Coloring.mk (fun x : ZMod 12 ↦ if x.val % 2 = 0 then 0 else 1) (by decide)⟩,
   ⟨Coloring.mk (fun x : ZMod 12 ↦ if x.val % 2 = 0 then 0 else 1) (by decide)⟩,
   ⟨Coloring.mk (fun x : ZMod 6 × ZMod 2 ↦
      if (x.1.val + x.2.val) % 2 = 0 then 0 else 1) (by decide)⟩⟩

private def zmod13CircNatAdj (u v : ℕ) : Bool :=
  u != v && ((u + 1) % 13 == v || (v + 1) % 13 == u || (u + 3) % 13 == v || (v + 3) % 13 == u)

private lemma zmod13Circ_1_3_fin_iff :
    ∀ u v : Fin 13, zmod13CircNatAdj u.1 v.1 = true ↔
      (circulantGraph ({1, 3} : Set (ZMod 13))).Adj
        ((zmodFinEquiv 13).symm u) ((zmodFinEquiv 13).symm v) := by decide

private def zmod13_13_Circuits : List (List ℕ) :=
  [[0, 10, 7, 4, 5, 8, 7, 6, 9, 8, 11, 10, 9, 12, 11, 1, 4, 3, 0, 1, 2, 3, 6, 5, 2, 12, 0],
   [0, 1, 11, 8, 7, 10, 11, 12, 0, 10, 9, 12, 2, 1, 4, 3, 2, 5, 4, 7, 6, 5, 8, 9, 6, 3, 0],
   [0, 3, 2, 12, 9, 6, 3, 4, 5, 6, 7, 8, 11, 10, 0, 12, 11, 1, 2, 5, 8, 9, 10, 7, 4, 1, 0],
   [0, 12, 9, 6, 3, 4, 5, 8, 11, 12, 2, 1, 0, 3, 2, 5, 6, 7, 8, 9, 10, 7, 4, 1, 11, 10, 0]]

/-- The order-13 circulant graph on `ZMod 13` with generating set `{1, 3}` (`Eulerian.tex:861`)
is 4-saturated Eulerian. -/
theorem circulant_zmod13_1_3_isSaturatedEulerian :
    (circulantGraph ({1, 3} : Set (ZMod 13))).IsSaturatedEulerian 4 :=
  saturated_circulant_of_natChecks 26 (zmodFinEquiv 13) zmod13Circ_1_3_fin_iff
    (by decide) (by decide) (by apply Fin.ext; rfl)
    (by decide) (by decide) (by decide) zmod13_13_Circuits rfl (by decide) (by decide) (by decide)

/-- The order-13 saturated circulant `circulantGraph ({1, 3} : Set (ZMod 13))` is not bipartite
(`Eulerian.tex:861`, witnessed by the 5-cycle `0 - 3 - 6 - 9 - 12 - 0`). -/
theorem circulant_zmod13_1_3_not_isBipartite :
    ¬ (circulantGraph ({1, 3} : Set (ZMod 13))).IsBipartite := by
  rintro ⟨c⟩
  have h03 : c 0 ≠ c 3 := c.valid (by decide)
  have h36 : c 3 ≠ c 6 := c.valid (by decide)
  have h69 : c 6 ≠ c 9 := c.valid (by decide)
  have h912 : c 9 ≠ c 12 := c.valid (by decide)
  have h120 : c 12 ≠ c 0 := c.valid (by decide)
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (c 0) with h0 | h0 <;> rcases h2 (c 3) with h3 | h3 <;>
    rcases h2 (c 6) with h6 | h6 <;> rcases h2 (c 9) with h9 | h9 <;>
    rcases h2 (c 12) with h12 | h12 <;> simp_all

private def order12Ind1NatAdj (u v : ℕ) : Bool :=
  let es : List (ℕ × ℕ) :=
    [(0,3),(0,6),(0,8),(0,9),(1,4),(1,7),(1,10),(1,11),
     (2,5),(2,7),(2,10),(2,11),(3,6),(3,8),(3,9),(4,7),(4,10),(4,11),
     (5,8),(5,9),(5,10),(6,8),(6,9),(7,11)]
  u != v && (es.any (· == (u, v)) || es.any (· == (v, u)))

private lemma order12Ind1NatAdj_fin_iff :
    ∀ u v : Fin 12, order12Ind1NatAdj u.1 v.1 = true ↔ order12FourRegInd1.Adj u v := by decide

private lemma order12Ind1NatAdj_iff (u v : ℕ) (hu : u < 12) (hv : v < 12) :
    order12Ind1NatAdj u v = true ↔ order12FourRegInd1.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  order12Ind1NatAdj_fin_iff ⟨u, hu⟩ ⟨v, hv⟩

private def order12Ind1Circuit0 : List ℕ :=
  [5, 8, 0, 3, 6, 8, 3, 9, 0, 6, 9, 5, 10, 1, 4, 7, 2, 10, 4, 11, 1, 7, 11, 2, 5]

/-- `order12FourRegInd1` (`fig:n12ind1`, `Eulerian.tex:863-870`) is 4-regular and Eulerian. -/
theorem order12FourRegInd1_isEulerianGraph :
    order12FourRegInd1.IsRegularOfDegree 4 ∧ order12FourRegInd1.IsEulerianGraph ∧
      order12FourRegInd1.edgeFinset.Nonempty := by
  have hreg : order12FourRegInd1.IsRegularOfDegree 4 :=
    isRegularOfDegree_of_natChecks order12Ind1NatAdj_iff
      (by decide : (List.range 12).all (fun u ↦ natDegree 12 order12Ind1NatAdj u == 4) = true)
  have heul := eulerianGraph_of_natChecks order12Ind1NatAdj_iff (by omega : 0 < 24)
    (by decide) (by decide) (by omega : 5 < 12)
    (by decide : circuitOkNat 12 24 order12Ind1NatAdj 5 order12Ind1Circuit0 = true)
  exact ⟨hreg, heul.1, heul.2.1⟩

end SaturatedOrder12And13

end Papers.arxiv_2304_11021
