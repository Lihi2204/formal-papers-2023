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

public import Papers.arxiv_2308_00501.FVSApprox
public import Papers.arxiv_2308_00501.FVSApproxPoly
public import Papers.arxiv_2308_00501.FeedbackVertexStepPoly
public import Papers.arxiv_2308_00501.HittingSetFPT

import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: FPT Algorithms for \textsc{BFVD} Parameterized by Feedback Vertex Number

This module proves the Section 4 algorithmic results of Goldmann–Kellerhals–Koana
(`arXiv:2308.00501`):

## Main results

* `Papers.«arxiv-2308.00501».graphDegeneracy_le_fvs_add_one`: a graph with an acyclic-inducing
  feedback vertex set `D` has degeneracy at most `|D| + 1`.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_fvn` (**Theorem 8 (`main.tex:545–547`)** and
  **Lemma 13 (`main.tex:645–647`)**): \textsc{BFVD} is decidable in time
  $O^*(2^{O(k^2 + \mathrm{fvn} \cdot k + \mathrm{fvn})})$ on all `k : ℕ`.
* `Papers.«arxiv-2308.00501».bfvdPosK_decidableInTimeO_fvn`: **Theorem 8 (`main.tex:545–547`)**
  with exact $O^*(2^{O(k^2 + \mathrm{fvn} \cdot k)})$ bound on `BFVDPosK` (`1 ≤ k`).
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_fvn_k`: \textsc{BFVD} is fixed-parameter tractable in
  `fvn + k`.
* `Papers.«arxiv-2308.00501».bfvdGe2_decidableInTimeO_fvn` (**Corollary 9**, `main.tex:553–555`):
  for `i ≥ 2`, \textsc{BFVD} is decidable in time $O^*(2^{O(\mathrm{fvn}^2)})$.
* `Papers.«arxiv-2308.00501».bfvdGe2_mem_FPT_fvn`: for `i ≥ 2`, \textsc{BFVD} is fixed-parameter
  tractable in the feedback vertex number `fvn` alone.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Degeneracy bound from a feedback vertex set -/

/-- If deleting `D` makes `G.induced` acyclic, then `graphDegeneracy G ≤ D.length + 1`. -/
theorem graphDegeneracy_le_fvs_add_one (G : Graph) (D : List ℕ)
    (hDacyc : (deleteVerts G D).induced.IsAcyclic) :
    graphDegeneracy G ≤ D.length + 1 := by
  classical
  rw [graphDegeneracy_eq, SimpleGraph.degeneracy_le_iff_of_finite, isSubgraphDegenerate_iff]
  intro S _ hSne
  by_cases hOut : ∃ v ∈ S, v.1 ∉ D
  · let S' : Set { u // u ∈ (deleteVerts G D).vertices } :=
      { x | ⟨x.1, (mem_deleteVerts_vertices.mp x.2).1⟩ ∈ S }
    have hS'ne : S'.Nonempty := by
      obtain ⟨v, hvS, hvNotD⟩ := hOut
      exact ⟨⟨v.1, mem_deleteVerts_vertices.mpr ⟨v.2, hvNotD⟩⟩, hvS⟩
    obtain ⟨x, hxS', hxdeg⟩ :=
      (isSubgraphDegenerate_iff.mp hDacyc.isSubgraphDegenerate_one) S' (Set.toFinite _) hS'ne
    let xv : { u // u ∈ G.vertices } := ⟨x.1, (mem_deleteVerts_vertices.mp x.2).1⟩
    refine ⟨xv, hxS', ?_⟩
    let A : Set { u // u ∈ G.vertices } := { w ∈ S | G.induced.Adj xv w ∧ w.1 ∈ D }
    let B : Set { u // u ∈ G.vertices } := { w ∈ S | G.induced.Adj xv w ∧ w.1 ∉ D }
    have hsub : { w ∈ S | G.induced.Adj xv w } ⊆ A ∪ B := by
      intro w hw
      by_cases hwD : w.1 ∈ D
      · exact Or.inl ⟨hw.1, hw.2, hwD⟩
      · exact Or.inr ⟨hw.1, hw.2, hwD⟩
    have hA_le : A.ncard ≤ D.length := by
      have himg : Subtype.val '' A ⊆ (D.toFinset : Set ℕ) := by
        rintro _ ⟨w, hw, rfl⟩; exact List.mem_toFinset.mpr hw.2.2
      calc A.ncard = (Subtype.val '' A).ncard :=
            (Set.ncard_image_of_injective A Subtype.val_injective).symm
        _ ≤ (D.toFinset : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = D.toFinset.card := Set.ncard_coe_finset _
        _ ≤ D.length := List.toFinset_card_le D
    have hB_le : B.ncard ≤ 1 := by
      let emb : { u // u ∈ (deleteVerts G D).vertices } → { u // u ∈ G.vertices } :=
        fun u => ⟨u.1, (mem_deleteVerts_vertices.mp u.2).1⟩
      have hinj : Function.Injective emb := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : { u // u ∈ G.vertices } → ℕ) h)
      have hB_img : B ⊆ emb '' { w ∈ S' | (deleteVerts G D).induced.Adj x w } := by
        intro w hw
        have hwV : w.1 ∈ (deleteVerts G D).vertices := mem_deleteVerts_vertices.mpr ⟨w.2, hw.2.2⟩
        refine ⟨⟨w.1, hwV⟩, ⟨hw.1, (deleteVerts_induced_adj_iff G D x ⟨w.1, hwV⟩).mpr hw.2.1⟩,
          rfl⟩
      calc B.ncard ≤ (emb '' { w ∈ S' | (deleteVerts G D).induced.Adj x w }).ncard :=
            Set.ncard_le_ncard hB_img (Set.toFinite _)
        _ = { w ∈ S' | (deleteVerts G D).induced.Adj x w }.ncard :=
            Set.ncard_image_of_injective _ hinj
        _ ≤ 1 := hxdeg
    calc { w ∈ S | G.induced.Adj xv w }.ncard
        ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
      _ ≤ D.length + 1 := Nat.add_le_add hA_le hB_le
  · push Not at hOut
    obtain ⟨v, hvS⟩ := hSne
    refine ⟨v, hvS, ?_⟩
    have himg : Subtype.val '' { w ∈ S | G.induced.Adj v w } ⊆ (D.toFinset : Set ℕ) := by
      rintro _ ⟨w, hw, rfl⟩; exact List.mem_toFinset.mpr (hOut w hw.1)
    calc { w ∈ S | G.induced.Adj v w }.ncard
        = (Subtype.val '' { w ∈ S | G.induced.Adj v w }).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (D.toFinset : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ = D.toFinset.card := Set.ncard_coe_finset _
      _ ≤ D.length := List.toFinset_card_le D
      _ ≤ D.length + 1 := Nat.le_succ _

/-! ### Helper for combining two `DecidableInTimeO` regimes via a polytime predicate -/

/-- Branching combinator for `DecidableInTimeO` on a polynomial-time decidable split `p`. -/
private theorem decidableInTimeO_ite {α : Type} {enc : α ↪ List Bool} {A A1 A2 : Set α}
    {p : α → Bool} {T1 T2 : α → ℝ}
    (hp : ComputableInPolyTime p enc encBool)
    (h1 : DecidableInTimeO A1 enc T1) (h2 : DecidableInTimeO A2 enc T2)
    (hT1 : ∀ a, 0 ≤ T1 a) (hT2 : ∀ a, 0 ≤ T2 a)
    (hA1 : ∀ a, p a = true → (a ∈ A ↔ a ∈ A1))
    (hA2 : ∀ a, p a = false → (a ∈ A ↔ a ∈ A2)) :
    ∃ e : ℕ, DecidableInTimeO A enc
      (fun a => (if p a = true then T1 a else T2 a) + (((enc a).length : ℝ) + 1) ^ e) := by
  obtain ⟨g1, t1, c1, hg1, hg1A, ht1⟩ := h1.exists_computableInO
  obtain ⟨g2, t2, c2, hg2, hg2A, ht2⟩ := h2.exists_computableInO
  obtain ⟨d, _, hp_deg⟩ := hp.exists_degree
  have h := hp_deg.inO.ite hg1 hg2
  refine ⟨d + 1, DecidableInTimeO.mono
    (T := fun a => ((((enc a).length + 1) ^ d + if p a then t1 a else t2 a : ℕ) : ℝ))
    (DecidableInTimeO.of_computableInO h (fun a => ?_) (fun _ => le_rfl))
    (c1 + c2 + 2) (fun a => ?_) (fun a => ?_)⟩
  · cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ← hg2A a]
      exact hA2 a hpa
    · simp only [↓reduceIte, ← hg1A a]
      exact hA1 a hpa
  · have hd : (((enc a).length : ℝ) + 1) ^ d ≤ (((enc a).length : ℝ) + 1) ^ (d + 1) :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (enc a).length : (0 : ℝ) ≤ _)])
        (Nat.le_succ d)
    have hc1 : (0 : ℝ) ≤ c1 := Nat.cast_nonneg c1
    have hc2 : (0 : ℝ) ≤ c2 := Nat.cast_nonneg c2
    have hpos : (0 : ℝ) ≤ (((enc a).length : ℝ) + 1) ^ (d + 1) := by positivity
    split_ifs with hpa
    · push_cast
      nlinarith [ht1 a, hT1 a]
    · push_cast
      nlinarith [ht2 a, hT2 a]
  · split_ifs
    · exact add_nonneg (hT1 a) (by positivity)
    · exact add_nonneg (hT2 a) (by positivity)

/-- Polynomial-time decidable sets are decidable in time `O((L + 1) ^ e)`. -/
private theorem decidableInTimeO_of_polyTime {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {p : α → Bool} (hp : ComputableInPolyTime p enc encBool)
    (hA : ∀ a, a ∈ A ↔ p a = true) :
    ∃ e : ℕ, DecidableInTimeO A enc (fun a => (((enc a).length : ℝ) + 1) ^ e) := by
  obtain ⟨d, _, hp_deg⟩ := hp.exists_degree
  exact ⟨d, DecidableInTimeO.of_computableInO hp_deg.inO hA (fun _ => by push_cast; exact le_rfl)⟩

/-! ### Top-level hoisted helpers for the large-`j` regime of Algorithm 1 -/

private def BFVDLargeJ : Set BFVDInstance :=
  { x | 1 ≤ x.i ∧ x.i ≤ x.j ∧ (fvsApprox x.graph).length + 1 < x.j ∧
    HasBFVDSolution x.graph.induced x.i x.j x.k }

private def fvnValid (x : BFVDInstance) : Bool :=
  decide (1 ≤ x.i) && decide (x.i ≤ x.j) && decide ((fvsApprox x.graph).length + 1 < x.j)

private def fvnTrivYes (x : BFVDInstance) : Bool :=
  decide (x.graph.distinctVertices.length < x.i + x.j) ||
  decide (x.graph.distinctVertices.length ≤ x.k)

private def fvnRounds (x : BFVDInstance) : ℕ :=
  if fvnValid x && !fvnTrivYes x then
    let D := fvsApprox x.graph
    let n := x.graph.distinctVertices.length
    let d := degenBound x.graph (degenOrder x.graph)
    let kCap := min n x.k
    let pow3k := 2 ^ (3 * kCap)
    let scanLim := n * 2 ^ d
    let Xmax := D.length + 2 * kCap
    let vcLim := (1 + Xmax + 2 ^ Xmax) ^ kCap * 2 ^ Xmax
    2 ^ D.length * pow3k * ((scanLim + 1) + (scanLim + 1) + (vcLim + 1))
  else 0

private abbrev fvnEncSt := encPair encFVNParam encFVNState

private def fvnInitSt (x : BFVDInstance) :
    ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState :=
  let D := fvsApprox x.graph
  let n := x.graph.distinctVertices.length
  let d := degenBound x.graph (degenOrder x.graph)
  let iCap := min n x.i
  let jCap := min n x.j
  let kCap := min n x.k
  let pow3k := 2 ^ (3 * kCap)
  let scanLim := n * 2 ^ d
  let Xmax := D.length + 2 * kCap
  let vcLim := (1 + Xmax + 2 ^ Xmax) ^ kCap * 2 ^ Xmax
  (((x.graph, D, iCap, jCap), (kCap, pow3k, scanLim, vcLim)),
   ((0, 0, 0), ((0, 0, []), ([], false)),
    ([], ([], 0, true, false), fvnValid x && fvnTrivYes x)))

private def fvnStepSt (st : ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState) :
    ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState :=
  (st.1, fvnStep st.1.1.1 st.1.1.2.1 st.1.1.2.2.1 st.1.1.2.2.2
    st.1.2.1 st.1.2.2.1 st.1.2.2.2.1 st.1.2.2.2.2 st.2)

private theorem fvnStepSt_iter (p : (Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))
    (s : FVNState) (t : ℕ) :
    (fvnStepSt)^[t] (p, s) =
      (p, (fvnStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

private theorem one_add_add_two_pow_le (m : ℕ) : 1 + m + 2 ^ m ≤ 2 ^ (m + 2) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  omega

private theorem length_encNat_le_of_lt_two_pow {a b : ℕ} (h : a < 2 ^ b) :
    (encNat a).length ≤ b := by
  change a.bits.length ≤ b
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

private theorem length_encList_nat_le_of_lt_two_pow {l : List ℕ} {B : ℕ}
    (h : ∀ c ∈ l, c < 2 ^ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := length_encNat_le_of_lt_two_pow (h a (List.mem_cons_self ..))
    have hr := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hmul : (rest.length + 1) * (2 * B + 1) = rest.length * (2 * B + 1) + (2 * B + 1) :=
      Nat.succ_mul ..
    omega

/-- Any subgraph `H` with `V(H) ⊆ V(G)` and `H.edges = G.edges` has scan bound `≤ G`'s scan
bound. -/
private theorem fvn_scan_all (G : Graph) :
    ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤
        G.distinctVertices.length * 2 ^ degenBound G (degenOrder G) := by
  intro H hHsub hHedges
  have hn_le : H.distinctVertices.length ≤ G.distinctVertices.length := by
    have hsub : H.distinctVertices.toFinset ⊆ G.distinctVertices.toFinset := fun v hv =>
      List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr
        (hHsub v (Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hv))))
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (Graph.nodup_distinctVertices H),
      List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G)] at hc
  have hd_le : degenBound H (degenOrder H) ≤ degenBound G (degenOrder G) := by
    rw [degenBound_eq_graphDegeneracy, degenBound_eq_graphDegeneracy]
    rw [graphDegeneracy_eq, graphDegeneracy_eq]
    let f : H.induced ↪g G.induced :=
      ⟨⟨fun u => ⟨u.1, hHsub u.1 u.2⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : { v // v ∈ G.vertices } → ℕ) h)⟩,
        by
          intro a b
          simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, hHedges]
          rfl⟩
    exact SimpleGraph.degeneracy_le_of_embedding f
  exact Nat.mul_le_mul hn_le (Nat.pow_le_pow_right (by omega) hd_le)

/-- `vcLim` monotonicity over `m ≤ Xmax` and `krem ≤ kCap`. -/
private theorem fvn_vc_all (Xmax kCap : ℕ) :
    ∀ m ≤ Xmax, ∀ krem ≤ kCap,
      (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ (1 + Xmax + 2 ^ Xmax) ^ kCap * 2 ^ Xmax := by
  intro m hm krem hkrem
  have hbase : 1 + m + 2 ^ m ≤ 1 + Xmax + 2 ^ Xmax := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hm; omega
  have h1 : (1 + m + 2 ^ m) ^ krem ≤ (1 + Xmax + 2 ^ Xmax) ^ kCap :=
    (Nat.pow_le_pow_left hbase krem).trans
      (Nat.pow_le_pow_right (by positivity : 0 < 1 + Xmax + 2 ^ Xmax) hkrem)
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) hm)

/-- Polynomial state-size invariant for `fvnStepSt` over `t ≤ fvnRounds x`. -/
private theorem fvnState_len_le (x : BFVDInstance) (t : ℕ) (ht : t ≤ fvnRounds x) :
    (fvnEncSt ((fvnStepSt)^[t] (fvnInitSt x))).length ≤
      1024 * ((encBFVD x).length + 1) ^ 2 + 1024 := by
  set L := (encBFVD x).length
  set D := fvsApprox x.graph
  set n := x.graph.distinctVertices.length
  set d := degenBound x.graph (degenOrder x.graph)
  set kCap := min n x.k
  set pow3k := 2 ^ (3 * kCap)
  set scanLim := n * 2 ^ d
  set Xmax := D.length + 2 * kCap
  set vcLim := (1 + Xmax + 2 ^ Xmax) ^ kCap * 2 ^ Xmax
  obtain ⟨hDnd, hDmem, _, _⟩ := fvsApprox_spec x.graph
  have hGL : (encGraph x.graph).length ≤ L := by
    change (encGraph x.graph).length ≤ (encBFVD x).length
    rw [encBFVD_apply]
    simp only [length_encPair]
    omega
  have hnL : n ≤ L := by
    have h1 := length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
      (fun _ hv => Graph.mem_distinctVertices.mp hv)
    exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
      x.graph.distinctVertices).trans h1).trans hGL
  have hDL : D.length ≤ n := by
    have hsub : D.toFinset ⊆ x.graph.distinctVertices.toFinset := fun v hv =>
      List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr (hDmem v (List.mem_toFinset.mp hv)))
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hDnd,
      List.toFinset_card_of_nodup (Graph.nodup_distinctVertices x.graph)] at hc
  have hd_le_n : d ≤ n := by
    rw [show d = graphDegeneracy x.graph from degenBound_eq_graphDegeneracy x.graph,
      graphDegeneracy_eq, SimpleGraph.degeneracy_le_iff_of_finite, isSubgraphDegenerate_iff]
    intro S _ hSne
    obtain ⟨v, hvS⟩ := hSne
    refine ⟨v, hvS, ?_⟩
    have himg : Subtype.val '' { w ∈ S | x.graph.induced.Adj v w } ⊆
        (x.graph.distinctVertices.toFinset : Set ℕ) := by
      rintro _ ⟨w, _, rfl⟩; exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr w.2)
    calc { w ∈ S | x.graph.induced.Adj v w }.ncard
        = (Subtype.val '' { w ∈ S | x.graph.induced.Adj v w }).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (x.graph.distinctVertices.toFinset : Set ℕ).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
      _ = x.graph.distinctVertices.toFinset.card := Set.ncard_coe_finset _
      _ = n := List.toFinset_card_of_nodup (Graph.nodup_distinctVertices x.graph)
  have hpow3k_bits : (encNat pow3k).length ≤ 3 * L + 1 :=
    length_encNat_le_of_lt_two_pow
      (Nat.pow_lt_pow_right (by omega) (by omega : 3 * kCap < 3 * L + 1))
  have hscanLim_bits : (encNat scanLim).length ≤ 2 * L + 1 := by
    refine length_encNat_le_of_lt_two_pow ?_
    have h1 : n < 2 ^ L := (hnL).trans_lt Nat.lt_two_pow_self
    have h2 : 2 ^ d ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (hd_le_n.trans hnL)
    calc scanLim = n * 2 ^ d := rfl
      _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_lt_of_le h1 h2 (Nat.two_pow_pos _)
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (2 * L + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hvcLim_bits : (encNat vcLim).length ≤ 3 * L ^ 2 + 5 * L + 1 := by
    refine length_encNat_le_of_lt_two_pow ?_
    have hX : Xmax ≤ 3 * L := by omega
    have hbase := one_add_add_two_pow_le Xmax
    have h1 : (1 + Xmax + 2 ^ Xmax) ^ kCap ≤ (2 ^ (Xmax + 2)) ^ kCap :=
      Nat.pow_le_pow_left hbase kCap
    have h2 : (2 ^ (Xmax + 2)) ^ kCap * 2 ^ Xmax = 2 ^ ((Xmax + 2) * kCap + Xmax) := by
      rw [← pow_mul, ← pow_add]
    have hexp : (Xmax + 2) * kCap + Xmax < 3 * L ^ 2 + 5 * L + 1 := by
      have hm1 : (Xmax + 2) * kCap ≤ (3 * L + 2) * L := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    exact (Nat.mul_le_mul_right _ h1).trans_eq h2 |>.trans_lt
      (Nat.pow_lt_pow_right (by omega) hexp)
  -- Bound the fixed parameter component `encFVNParam (fvnInitSt x).1`
  have hParam : (encFVNParam (fvnInitSt x).1).length ≤ 6 * L ^ 2 + 32 * L + 20 := by
    have hD_enc : (encList encNat D).length ≤ L :=
      (length_encList_nodup_subset_vertices_le hDnd hDmem).trans hGL
    have hiU : (encUnary (min n x.i)).length ≤ L := by
      change (List.replicate (min n x.i) true).length ≤ L; simp; omega
    have hjU : (encUnary (min n x.j)).length ≤ L := by
      change (List.replicate (min n x.j) true).length ≤ L; simp; omega
    have hkU : (encUnary kCap).length ≤ L := by
      change (List.replicate kCap true).length ≤ L; simp; omega
    change (encFVNParam ((x.graph, D, min n x.i, min n x.j),
      (kCap, pow3k, scanLim, vcLim))).length ≤ 6 * L ^ 2 + 32 * L + 20
    rw [length_encFVNParam]
    dsimp only
    omega
  have hiter : (fvnStepSt)^[t] (fvnInitSt x) =
      (((x.graph, D, min n x.i, min n x.j), (kCap, pow3k, scanLim, vcLim)),
       (fvnStep x.graph D (min n x.i) (min n x.j) kCap pow3k scanLim vcLim)^[t]
         ((0, 0, 0), ((0, 0, []), ([], false)),
          ([], ([], 0, true, false), fvnValid x && fvnTrivYes x))) :=
    fvnStepSt_iter _ _ t
  rw [hiter]
  dsimp only [fvnEncSt]
  rw [length_encPair]
  dsimp only
  -- Split on whether `fvnValid x && !fvnTrivYes x` is true
  by_cases hrun : (fvnValid x && !fvnTrivYes x) = true
  · have htrivF : (fvnValid x && fvnTrivYes x) = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrun
      simp [hrun.2]
    rw [htrivF]
    have hR_eq : fvnRounds x =
        2 ^ D.length * pow3k * ((scanLim + 1) + (scanLim + 1) + (vcLim + 1)) := by
      simp only [fvnRounds, hrun, ↓reduceIte, D, n, d, kCap, pow3k, scanLim, Xmax, vcLim]
    set block := (scanLim + 1) + (scanLim + 1) + (vcLim + 1)
    have hblock_pos : 0 < block := by omega
    set q := t / block
    set rem := t % block
    have ht_eq : t = rem + q * block := by
      have hdm := Nat.div_add_mod t block
      rw [Nat.mul_comm] at hdm
      change t = t % block + t / block * block
      omega
    have hq_le : q ≤ 2 ^ D.length * pow3k := by
      rw [hR_eq] at ht
      exact (Nat.div_le_div_right ht).trans_eq (Nat.mul_div_cancel _ hblock_pos)
    have hq_bits : (encNat q).length ≤ 4 * L + 1 := by
      refine length_encNat_le_of_lt_two_pow ?_
      have hpow : 2 ^ D.length * pow3k = 2 ^ (D.length + 3 * kCap) := (pow_add 2 _ _).symm
      exact hq_le.trans_lt (hpow ▸ Nat.pow_lt_pow_right (by omega) (by omega))
    obtain ⟨ans_q, hiter_q, _⟩ := fvnStep_branches_iter x.graph D (min n x.i) (min n x.j)
      kCap pow3k scanLim vcLim (fvn_scan_all x.graph) (fvn_vc_all Xmax kCap) q
    rw [ht_eq, Function.iterate_add_apply, hiter_q]
    have hinv := fvnStep_branch_mid_inv x.graph D (min n x.i) (min n x.j) kCap pow3k scanLim vcLim
      hDnd hDmem (fvn_scan_all x.graph) q ans_q (Nat.mod_lt t hblock_pos)
    set st := (fvnStep x.graph D (min n x.i) (min n x.j) kCap pow3k scanLim vcLim)^[rem]
      ((q, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans_q))
    have hst_pair : (encNat st.1.1).length ≤ 4 * L + 1 := by rw [hinv.1]; exact hq_bits
    have hst_ph : (encUnary st.1.2.1).length ≤ 2 := by
      change (List.replicate st.1.2.1 true).length ≤ 2
      simp only [List.length_replicate]
      exact hinv.2.1
    have hst_tk : (encNat st.1.2.2).length ≤ 3 * L ^ 2 + 5 * L + 1 := by
      refine (length_encNat_mono hinv.2.2.1).trans ?_
      rcases le_total scanLim vcLim with h | h
      · rw [max_eq_right h]; exact hvcLim_bits
      · rw [max_eq_left h]; exact hscanLim_bits.trans (by nlinarith)
    have hst_sc1 : (encUnary st.2.1.1.1).length ≤ L := by
      change (List.replicate st.2.1.1.1 true).length ≤ L
      simp only [List.length_replicate]
      exact hinv.2.2.2.1.trans hnL
    have hst_sc2 : (encNat st.2.1.1.2.1).length ≤ L :=
      length_encNat_le_of_lt_two_pow
        (hinv.2.2.2.2.1.trans_le (Nat.pow_le_pow_right (by omega) (hd_le_n.trans hnL)))
    have hst_sc3 : (encList encNat st.2.1.1.2.2).length ≤ L :=
      (length_encList_nodup_subset_vertices_le hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.1).trans hGL
    have hst_R' : (encList encNat st.2.1.2.1).length ≤ L :=
      (length_encList_nodup_subset_vertices_le hinv.2.2.2.2.2.2.2.1
        hinv.2.2.2.2.2.2.2.2.1).trans hGL
    have hst_vcX : (encList encNat st.2.2.1).length ≤ L :=
      (length_encList_nodup_subset_vertices_le hinv.2.2.2.2.2.2.2.2.2.1
        hinv.2.2.2.2.2.2.2.2.2.2.1).trans hGL
    have hst_digs : (encList encNat st.2.2.2.1.1).length ≤ 6 * L ^ 2 + 5 * L := by
      have h1 := length_encList_nat_le_of_lt_two_pow (l := st.2.2.2.1.1) (B := 3 * L + 2)
        (fun c hc => (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc).trans_le
          ((one_add_add_two_pow_le Xmax).trans (Nat.pow_le_pow_right (by omega) (by omega))))
      have h2 : st.2.2.2.1.1.length ≤ L := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by omega)
      calc (encList encNat st.2.2.2.1.1).length
          ≤ st.2.2.2.1.1.length * (2 * (3 * L + 2) + 1) := h1
        _ ≤ L * (2 * (3 * L + 2) + 1) := Nat.mul_le_mul_right _ h2
        _ = 6 * L ^ 2 + 5 * L := by ring
    have hst_mask : (encNat st.2.2.2.1.2.1).length ≤ 3 * L :=
      length_encNat_le_of_lt_two_pow
        (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hSt : (encFVNState st).length ≤ 256 * (L + 1) ^ 2 + 256 := by
      have hsq : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
      have hlin : L ≤ (L + 1) ^ 2 := by
        calc L ≤ L + 1 := Nat.le_succ L
          _ ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
          _ = (L + 1) ^ 2 := (sq _).symm
      rw [length_encFVNState]
      simp only [encBool_apply, List.length_singleton]
      omega
    have hP' : (encFVNParam ((x.graph, D, min n x.i, min n x.j),
        (kCap, pow3k, scanLim, vcLim))).length ≤ 6 * L ^ 2 + 32 * L + 20 := hParam
    have hsq : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
    have hlin : L ≤ (L + 1) ^ 2 := by
      calc L ≤ L + 1 := Nat.le_succ L
        _ ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
        _ = (L + 1) ^ 2 := (sq _).symm
    omega
  · have ht0 : t = 0 := by
      have hr0 : fvnRounds x = 0 := by
        simp only [fvnRounds, Bool.eq_false_iff.mpr hrun, Bool.false_eq_true, ↓reduceIte]
      omega
    subst ht0
    rw [Function.iterate_zero_apply]
    have hSt0 : (encFVNState ((0, 0, 0), ((0, 0, []), ([], false)),
        ([], ([], 0, true, false), fvnValid x && fvnTrivYes x))).length ≤ 64 := by
      rw [length_encFVNState]
      dsimp only
      simp only [encList_nil, encBool_apply, List.length_nil, List.length_singleton]
      have h0 : (encNat 0).length = 0 := by rfl
      have hU0 : (encUnary 0).length = 0 := by rfl
      rw [h0, hU0]
      omega
    have hP' : (encFVNParam ((x.graph, D, min n x.i, min n x.j),
        (kCap, pow3k, scanLim, vcLim))).length ≤ 6 * L ^ 2 + 32 * L + 20 := hParam
    have hsq : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
    have hlin : L ≤ (L + 1) ^ 2 := by
      calc L ≤ L + 1 := Nat.le_succ L
        _ ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
        _ = (L + 1) ^ 2 := (sq _).symm
    omega

/-- Correctness of the `fvnStepSt` machine for `BFVDLargeJ`. -/
private theorem fvn_spec (x : BFVDInstance) :
    x ∈ BFVDLargeJ ↔ ((fvnStepSt)^[fvnRounds x] (fvnInitSt x)).2.2.2.2.2 = true := by
  set D := fvsApprox x.graph
  set n := x.graph.distinctVertices.length
  set d := degenBound x.graph (degenOrder x.graph)
  set kCap := min n x.k
  set pow3k := 2 ^ (3 * kCap)
  set scanLim := n * 2 ^ d
  set Xmax := D.length + 2 * kCap
  set vcLim := (1 + Xmax + 2 ^ Xmax) ^ kCap * 2 ^ Xmax
  obtain ⟨hDnd, hDmem, hDacyc, _⟩ := fvsApprox_spec x.graph
  rw [fvnInitSt, fvnStepSt_iter]
  dsimp only
  by_cases hval : fvnValid x = true
  · have hv : 1 ≤ x.i ∧ x.i ≤ x.j ∧ D.length + 1 < x.j := by
      simpa [fvnValid, D, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hval
    by_cases htr : fvnTrivYes x = true
    · have hr0 : fvnRounds x = 0 := by simp [fvnRounds, hval, htr]
      rw [hr0, Function.iterate_zero_apply]
      simp only [hval, htr, Bool.and_self, iff_true, BFVDLargeJ, Set.mem_ofPred_eq]
      refine ⟨hv.1, hv.2.1, hv.2.2, ?_⟩
      simp only [fvnTrivYes, Bool.or_eq_true, decide_eq_true_eq] at htr
      rcases htr with hlt | hle
      · rw [hasBFVDSolution_iff]
        refine ⟨∅, isBFVDSolution_iff.mpr ⟨by simp, ?_⟩⟩
        rw [isBicliqueFree_iff, hasBiclique_iff]
        rintro ⟨S, T, hST⟩
        obtain ⟨hdisj, hSc, hTc, _⟩ := isBiclique_iff.mp hST
        have hcard : (S ∪ T).card = x.i + x.j := by
          rw [Finset.card_union_of_disjoint hdisj, hSc, hTc]
        have hle_n : (S ∪ T).card ≤ n := by
          let E₀ : Set { u // u ∈ x.graph.vertices } := (∅ : Finset { u // u ∈ x.graph.vertices })
          let toN : (E₀ᶜ : Set { u // u ∈ x.graph.vertices }) → ℕ := fun v => v.1.1
          have himg : (S ∪ T).image toN ⊆ x.graph.distinctVertices.toFinset := by
            intro u hu
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
            exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr v.1.2)
          have hinj : Function.Injective toN := fun a b h => Subtype.ext (Subtype.ext h)
          calc (S ∪ T).card = ((S ∪ T).image toN).card :=
                (Finset.card_image_of_injective (S ∪ T) hinj).symm
            _ ≤ x.graph.distinctVertices.toFinset.card := Finset.card_le_card himg
            _ = n := List.toFinset_card_of_nodup (Graph.nodup_distinctVertices x.graph)
        omega
      · rw [hasBFVDSolution_induced_iff_exists_list]
        refine ⟨x.graph.distinctVertices, Graph.nodup_distinctVertices x.graph,
          fun _ h => Graph.mem_distinctVertices.mp h, hle, ?_⟩
        rw [isBicliqueFree_iff, hasBiclique_iff]
        rintro ⟨S, T, hST⟩
        obtain ⟨_, hSc, _, _⟩ := isBiclique_iff.mp hST
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, _⟩ := hne
        exact (mem_deleteVerts_vertices.mp v.2).2 (Graph.mem_distinctVertices.mpr
          (mem_deleteVerts_vertices.mp v.2).1)
    · have htrf := Bool.eq_false_iff.mpr htr
      have hnt : x.i + x.j ≤ n ∧ x.k < n := by
        simp only [fvnTrivYes, Bool.or_eq_false_iff, decide_eq_false_iff_not,
          not_lt, not_le] at htrf
        exact htrf
      have hi_eq : min n x.i = x.i := Nat.min_eq_right (by omega)
      have hj_eq : min n x.j = x.j := Nat.min_eq_right (by omega)
      have hk_eq : min n x.k = x.k := Nat.min_eq_right hnt.2.le
      have hr_eq : fvnRounds x =
          2 ^ D.length * pow3k * ((scanLim + 1) + (scanLim + 1) + (vcLim + 1)) := by
        simp only [fvnRounds, hval, htrf, Bool.not_false, Bool.and_self, ↓reduceIte,
          D, n, d, kCap, pow3k, scanLim, Xmax, vcLim]
      rw [hr_eq, htrf, Bool.and_false]
      obtain ⟨ans, hst, hans⟩ := fvnStep_branches_iter x.graph D (min n x.i) (min n x.j)
        kCap pow3k scanLim vcLim (fvn_scan_all x.graph) (fvn_vc_all Xmax kCap)
        (2 ^ D.length * pow3k)
      rw [hst]
      dsimp only
      rw [hans, hi_eq, hj_eq, show kCap = x.k from hk_eq, show pow3k = 2 ^ (3 * x.k) by
        simp [pow3k, kCap, hk_eq]]
      rw [fvnFollow_spec hv.1 hv.2.1 hDnd hDmem hDacyc hv.2.2]
      have hgt : (fvsApprox x.graph).length + 1 < x.j := hv.2.2
      simp only [BFVDLargeJ, Set.mem_ofPred_eq, hv.1, hv.2.1, hgt, true_and]
  · have hvalf := Bool.eq_false_iff.mpr hval
    have hr0 : fvnRounds x = 0 := by simp [fvnRounds, hvalf]
    rw [hr0, Function.iterate_zero_apply]
    simp only [hvalf, Bool.false_and, Bool.false_eq_true, iff_false, BFVDLargeJ, Set.mem_ofPred_eq]
    intro h
    have : fvnValid x = true := by
      simp [fvnValid, h.1, h.2.1, h.2.2.1]
    rw [this] at hvalf; cases hvalf

/-- Round-count upper bound for `fvnRounds x` (Lemma 13 time analysis). -/
private theorem fvnRounds_le (x : BFVDInstance) :
    fvnRounds x + 1 ≤
      32 * 2 ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) *
        ((encBFVD x).length + 1) ^ 2 := by
  by_cases hrun : (fvnValid x && !fvnTrivYes x) = true
  · set D := fvsApprox x.graph
    set n := x.graph.distinctVertices.length
    set d := degenBound x.graph (degenOrder x.graph)
    set k := x.k
    set f := graphFVN x.graph
    set L := (encBFVD x).length
    have hnt : x.i + x.j ≤ n ∧ k < n := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', fvnTrivYes, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, not_lt, not_le] at hrun
      exact hrun.2
    have hk_eq : min n k = k := Nat.min_eq_right hnt.2.le
    obtain ⟨_, _, hDacyc, hDle⟩ := fvsApprox_spec x.graph
    have hd_le : d ≤ 7 * f + 1 := by
      rw [show d = graphDegeneracy x.graph from degenBound_eq_graphDegeneracy x.graph]
      exact (graphDegeneracy_le_fvs_add_one x.graph D hDacyc).trans
        (Nat.add_le_add_right hDle 1)
    have hnL : n ≤ L := by
      have hGL : (encGraph x.graph).length ≤ L := by
        change (encGraph x.graph).length ≤ (encBFVD x).length
        rw [encBFVD_apply]
        simp only [length_encPair]
        omega
      have h1 := length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices x.graph)
        (fun _ hv => Graph.mem_distinctVertices.mp hv)
      exact ((SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
        x.graph.distinctVertices).trans h1).trans hGL
    set Xmax := D.length + 2 * k
    have hDle' : D.length ≤ 7 * f := hDle
    have hX_le : Xmax ≤ 7 * f + 2 * k := by omega
    have hk_sq : k ≤ k ^ 2 := by
      cases k with
      | zero => simp
      | succ m => nlinarith
    have hvc_le : (1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax ≤ 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := by
      have h1 := one_add_add_two_pow_le Xmax
      have h2 : (1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax ≤ (2 ^ (Xmax + 2)) ^ k * 2 ^ Xmax :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 k)
      have h3 : (2 ^ (Xmax + 2)) ^ k * 2 ^ Xmax = 2 ^ ((Xmax + 2) * k + Xmax) := by
        rw [← pow_mul, ← pow_add]
      have hexp : (Xmax + 2) * k + Xmax ≤ 6 * k ^ 2 + 7 * f * k + 7 * f := by
        have hm : (Xmax + 2) * k ≤ (7 * f + 2 * k + 2) * k := Nat.mul_le_mul_right k (by omega)
        nlinarith
      exact h2.trans_eq h3 |>.trans (Nat.pow_le_pow_right (by omega) hexp)
    have hscan_le : n * 2 ^ d + 1 ≤ 2 * (L + 1) * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := by
      have h1 : 2 ^ d ≤ 2 * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := by
        calc 2 ^ d ≤ 2 ^ (7 * f + 1) := Nat.pow_le_pow_right (by omega) hd_le
          _ = 2 * 2 ^ (7 * f) := by rw [pow_succ]; ring
          _ ≤ 2 * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : n * 2 ^ d ≤ L * (2 * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f)) :=
        Nat.mul_le_mul hnL h1
      have h3 : 1 ≤ 2 * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := by
        have := Nat.two_pow_pos (6 * k ^ 2 + 7 * f * k + 7 * f); omega
      nlinarith
    have hblock_le :
        (n * 2 ^ d + 1) + (n * 2 ^ d + 1) + ((1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax + 1) ≤
        6 * (L + 1) * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := by
      have hpos : 1 ≤ 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f) := Nat.two_pow_pos _
      nlinarith
    have hpref_le : 2 ^ D.length * 2 ^ (3 * k) ≤ 2 ^ (3 * k ^ 2 + 7 * f) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hr_eq : fvnRounds x =
        2 ^ D.length * 2 ^ (3 * k) *
          ((n * 2 ^ d + 1) + (n * 2 ^ d + 1) + ((1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax + 1)) := by
      simp only [fvnRounds, hrun, ↓reduceIte, D, n, d, k, hk_eq, Xmax]
    rw [hr_eq]
    have hprod : 2 ^ D.length * 2 ^ (3 * k) *
        ((n * 2 ^ d + 1) + (n * 2 ^ d + 1) + ((1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax + 1)) ≤
        6 * (L + 1) * 2 ^ (9 * k ^ 2 + 7 * f * k + 14 * f) := by
      calc 2 ^ D.length * 2 ^ (3 * k) *
            ((n * 2 ^ d + 1) + (n * 2 ^ d + 1) + ((1 + Xmax + 2 ^ Xmax) ^ k * 2 ^ Xmax + 1))
          ≤ 2 ^ (3 * k ^ 2 + 7 * f) * (6 * (L + 1) * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f)) :=
            Nat.mul_le_mul hpref_le hblock_le
        _ = 6 * (L + 1) * (2 ^ (3 * k ^ 2 + 7 * f) * 2 ^ (6 * k ^ 2 + 7 * f * k + 7 * f)) := by
            ring
        _ = 6 * (L + 1) * 2 ^ (9 * k ^ 2 + 7 * f * k + 14 * f) := by
            rw [← pow_add]; congr 2; ring
    have hexp : 2 ^ (9 * k ^ 2 + 7 * f * k + 14 * f) ≤ 2 ^ (14 * (k ^ 2 + f * k + f)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hL2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    have hpos : 1 ≤ 2 ^ (14 * (k ^ 2 + f * k + f)) := Nat.two_pow_pos _
    nlinarith
  · have hr0 : fvnRounds x = 0 := by
      simp only [fvnRounds, Bool.eq_false_iff.mpr hrun, Bool.false_eq_true, ↓reduceIte]
    rw [hr0]
    have h1 : 1 ≤ 2 ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) :=
      Nat.two_pow_pos _
    have h2 : 1 ≤ ((encBFVD x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    nlinarith

/-- Large-`j` regime of Algorithm 1 runs in time
$O^*(2^{14(k^2 + \mathrm{fvn} \cdot k + \mathrm{fvn})})$. -/
private theorem bfvdLargeJ_decidableInTimeO :
    ∃ e : ℕ, DecidableInTimeO BFVDLargeJ encBFVD
      (fun x => (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hK : ComputableInPolyTime BFVDInstance.k encBFVD encNat := by fun_prop
  have hD : ComputableInPolyTime (fun x : BFVDInstance => fvsApprox x.graph)
      encBFVD (encList encNat) := computableInPolyTime_fvsApprox.comp hGraph
  have hDlen_u : ComputableInPolyTime (fun x : BFVDInstance => (fvsApprox x.graph).length)
      encBFVD encUnary := (length_list encNat).comp hD
  have hDlen_b := unary_to_binary.comp hDlen_u
  have hvalid : ComputableInPolyTime fvnValid encBFVD encBool :=
    (bool_and.comp ((bool_and.comp ((binary_le.comp ((const (encOut := encNat) 1).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).prod
      (binary_lt.comp ((binary_add.comp (hDlen_b.prod (const (encOut := encNat) 1))).prod
        hJ)))).of_enc_eq fun _ => rfl
  have hn_u : ComputableInPolyTime (fun x : BFVDInstance => x.graph.distinctVertices.length)
      encBFVD encUnary :=
    ((length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
        hGraph)).of_enc_eq fun _ => rfl
  have hn_b := unary_to_binary.comp hn_u
  have hord := computableInPolyTime_degenOrder.comp hGraph
  have hd_u := computableInPolyTime_degenBound.comp (hGraph.prod hord)
  have htriv : ComputableInPolyTime fvnTrivYes encBFVD encBool :=
    (bool_or.comp ((binary_lt.comp (hn_b.prod (binary_add.comp (hI.prod hJ)))).prod
      (binary_le.comp (hn_b.prod hK)))).of_enc_eq fun _ => rfl
  have hiCap := binary_min_unary' hn_u hI
  have hjCap := binary_min_unary' hn_u hJ
  have hkCap := binary_min_unary' hn_u hK
  have hpow3k := binary_two_pow.comp (unary_mul.comp ((const (encOut := encUnary) 3).prod hkCap))
  have hscanLim := binary_mul.comp (hn_b.prod (binary_two_pow.comp hd_u))
  have hXmax_u := unary_add.comp (hDlen_u.prod
    (unary_mul.comp ((const (encOut := encUnary) 2).prod hkCap)))
  have hXmax_b := unary_to_binary.comp hXmax_u
  have hpowX := binary_two_pow.comp hXmax_u
  have hbaseX := binary_add.comp
    ((binary_add.comp ((const (encOut := encNat) 1).prod hXmax_b)).prod hpowX)
  have hvcLim := binary_mul.comp ((binary_pow.comp (hbaseX.prod hkCap)).prod hpowX)
  have hrounds : ComputableInPolyTime fvnRounds encBFVD encNat := by
    have hpowD := binary_two_pow.comp hDlen_u
    have hbl := binary_add.comp
      ((binary_add.comp ((binary_add.comp (hscanLim.prod (const (encOut := encNat) 1))).prod
        (binary_add.comp (hscanLim.prod (const (encOut := encNat) 1))))).prod
        (binary_add.comp (hvcLim.prod (const (encOut := encNat) 1))))
    have hprod := binary_mul.comp ((binary_mul.comp (hpowD.prod hpow3k)).prod hbl)
    exact (ComputableInPolyTime.ite (bool_and.comp (hvalid.prod (bool_not.comp htriv)))
      hprod (const (encOut := encNat) 0)).of_enc_eq fun x => by
        simp only [Function.comp_apply, fvnRounds]
  have hinit : ComputableInPolyTime fvnInitSt encBFVD fvnEncSt := by
    let encScan := encPair encUnary (encPair encNat (encList encNat))
    let encVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
    exact (((hGraph.prod (hD.prod (hiCap.prod hjCap))).prod
        (hkCap.prod (hpow3k.prod (hscanLim.prod hvcLim)))).prod
      (((const (encOut := encPair encNat (encPair encUnary encNat)) (0, 0, 0)).prod
        (((const (encOut := encScan) (0, 0, [])).prod
          (const (encOut := encPair (encList encNat) encBool) ([], false))).prod
          ((const (encOut := encList encNat) []).prod
            ((const (encOut := encVC) ([], 0, true, false)).prod
              (bool_and.comp (hvalid.prod htriv)))))))).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime fvnStepSt fvnEncSt fvnEncSt :=
    ((fst encFVNParam encFVNState).prod computableInPolyTime_fvnStep).of_enc_eq fun _ => rfl
  have hextract : ComputableInPolyTime
      (fun st : ((Graph × List ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × FVNState => st.2.2.2.2.2)
      fvnEncSt encBool := by
    let encScan := encPair encUnary (encPair encNat (encList encNat))
    let encVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
    let encS1 := encPair encNat (encPair encUnary encNat)
    let encS21 := encPair encScan (encPair (encList encNat) encBool)
    let encS22 := encPair (encList encNat) (encPair encVC encBool)
    exact ((snd encVC encBool).comp
      ((snd (encList encNat) (encPair encVC encBool)).comp
        ((snd encS21 encS22).comp
          ((snd encS1 (encPair encS21 encS22)).comp
            (snd encFVNParam encFVNState))))).of_enc_eq fun _ => rfl
  have hB : PolyBounded (fun x : BFVDInstance => (encBFVD x).length)
      (fun x => 1024 * ((encBFVD x).length + 1) ^ 2 + 1024) :=
    PolyBounded.of_forall_le 2048 2 (fun x => by
      have h1 : 1 ≤ ((encBFVD x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      nlinarith)
  obtain ⟨e, hdec⟩ := decidableInTimeO_of_iterate_polyStep hrounds hinit hstep hextract _ hB
    fvnState_len_le fvn_spec
  clear hGraph hI hJ hK hD hDlen_u hDlen_b hvalid hn_u hn_b hord hd_u htriv hiCap hjCap hkCap
    hpow3k hscanLim hXmax_u hXmax_b hpowX hbaseX hvcLim hrounds hinit hstep hextract hB
  refine ⟨e + 2, hdec.mono 32 (fun x => ?_) (fun _ => by positivity)⟩
  have hle_r : ((fvnRounds x : ℝ) + 1) ≤
      32 * (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) *
        (((encBFVD x).length : ℝ) + 1) ^ 2 := by
    exact_mod_cast fvnRounds_le x
  have hmul := mul_le_mul_of_nonneg_right hle_r
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  have hexp : (((encBFVD x).length : ℝ) + 1) ^ (e + 2) =
      (((encBFVD x).length : ℝ) + 1) ^ 2 * (((encBFVD x).length : ℝ) + 1) ^ e := by
    rw [pow_add]; ring
  rw [hexp, Nat.cast_ofNat]
  linarith

/-! ### Section 4 main theorems: Theorem 8, Lemma 13, and Corollary 9 -/

/-- **Theorem 8 (`main.tex:545–547`)** & **Lemma 13 (`main.tex:645–647`)**:
\textsc{BFVD} is decidable in time $O^*(2^{O(k^2 + \mathrm{fvn} \cdot k + \mathrm{fvn})})$ (and
hence $O^*(2^{O(k^2 + \mathrm{fvn} \cdot k)})$ on `BFVDPosK` for $k \ge 1$). -/
theorem bfvd_decidableInTimeO_fvn :
    ∃ c e : ℕ, DecidableInTimeO BFVD encBFVD
      (fun x => (2 : ℝ) ^ (c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hDlen_b := unary_to_binary.comp
    ((length_list encNat).comp (computableInPolyTime_fvsApprox.comp hGraph))
  -- Polytime selector `pSmall x`: `1 ≤ i ≤ j ≤ |D| + 1`
  let pSmall : BFVDInstance → Bool := fun x =>
    decide (1 ≤ x.i) && decide (x.i ≤ x.j) && decide (x.j ≤ (fvsApprox x.graph).length + 1)
  have hpSmall : ComputableInPolyTime pSmall encBFVD encBool :=
    (bool_and.comp ((bool_and.comp ((binary_le.comp ((const (encOut := encNat) 1).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).prod
      (binary_le.comp (hJ.prod (binary_add.comp (hDlen_b.prod
        (const (encOut := encNat) 1))))))).of_enc_eq fun _ => rfl
  obtain ⟨e1, hdec1⟩ := bfvd_decidableInTimeO_hittingSet_sharp
  obtain ⟨e2, hdec2⟩ := bfvdLargeJ_decidableInTimeO
  obtain ⟨e3, hcomb⟩ := decidableInTimeO_ite hpSmall hdec1 hdec2
    (fun _ => by positivity) (fun _ => by positivity)
    (fun _ _ => Iff.rfl)
    (fun x hfalse => by
      simp only [pSmall, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hfalse
      simp only [mem_BFVD_iff, BFVDLargeJ, Set.mem_ofPred_eq]
      constructor
      · intro hx
        have h1 : 1 ≤ x.i := hx.1
        have h2 : x.i ≤ x.j := hx.2.1
        have hgt : (fvsApprox x.graph).length + 1 < x.j := by
          rcases hfalse with (ha | hb) | hc
          · omega
          · omega
          · exact hc
        exact ⟨h1, h2, hgt, hx.2.2⟩
      · intro hx; exact ⟨hx.1, hx.2.1, hx.2.2.2⟩)
  refine ⟨14, max e1 (max e2 e3), hcomb.mono 3 (fun x => ?_) (fun _ => by positivity)⟩
  set L : ℝ := ((encBFVD x).length : ℝ)
  set E : ℕ := max e1 (max e2 e3)
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith [(Nat.cast_nonneg (encBFVD x).length : (0 : ℝ) ≤ L)]
  have he1 : (L + 1) ^ e1 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have he2 : (L + 1) ^ e2 ≤ (L + 1) ^ E :=
    pow_le_pow_right₀ hL1 ((le_max_left _ _).trans (le_max_right _ _))
  have he3 : (L + 1) ^ e3 ≤ (L + 1) ^ E :=
    pow_le_pow_right₀ hL1 ((le_max_right _ _).trans (le_max_right _ _))
  have hpow_ge1 :
      (1 : ℝ) ≤ (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) :=
    one_le_pow₀ (by norm_num)
  split_ifs with hp
  · -- Small-`j` regime: `1 ≤ i ≤ j ≤ |D| + 1 ≤ 7 * fvn + 1`
    have hs : 1 ≤ x.i ∧ x.i ≤ x.j ∧ x.j ≤ (fvsApprox x.graph).length + 1 := by
      simpa [pSmall, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hp
    obtain ⟨_, _, hDacyc, hDle⟩ := fvsApprox_spec x.graph
    set f := graphFVN x.graph
    set k := x.k
    have hd_le : graphDegeneracy x.graph ≤ 7 * f + 1 :=
      (graphDegeneracy_le_fvs_add_one x.graph (fvsApprox x.graph) hDacyc).trans (by omega)
    have hij_le : max 1 (x.i + x.j) ≤ 2 ^ (f + 4) := by
      have hf2 : f < 2 ^ f := Nat.lt_two_pow_self
      have h16 : 2 ^ (f + 4) = 16 * 2 ^ f := by rw [pow_add]; ring
      omega
    have hk_sq : k ≤ k ^ 2 := by
      cases k with
      | zero => simp
      | succ m => nlinarith
    have hnat : 2 ^ graphDegeneracy x.graph * (max 1 (x.i + x.j)) ^ k ≤
        2 * 2 ^ (14 * (k ^ 2 + f * k + f)) := by
      have h1 : 2 ^ graphDegeneracy x.graph ≤ 2 * 2 ^ (7 * f) := by
        calc 2 ^ graphDegeneracy x.graph ≤ 2 ^ (7 * f + 1) := Nat.pow_le_pow_right (by omega) hd_le
          _ = 2 * 2 ^ (7 * f) := by rw [pow_succ]; ring
      have h2 : (max 1 (x.i + x.j)) ^ k ≤ 2 ^ (f * k + 4 * k ^ 2) := by
        calc (max 1 (x.i + x.j)) ^ k ≤ (2 ^ (f + 4)) ^ k := Nat.pow_le_pow_left hij_le k
          _ = 2 ^ ((f + 4) * k) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ (f * k + 4 * k ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      calc 2 ^ graphDegeneracy x.graph * (max 1 (x.i + x.j)) ^ k
          ≤ (2 * 2 ^ (7 * f)) * 2 ^ (f * k + 4 * k ^ 2) := Nat.mul_le_mul h1 h2
        _ = 2 * (2 ^ (7 * f) * 2 ^ (f * k + 4 * k ^ 2)) := by ring
        _ = 2 * 2 ^ (7 * f + (f * k + 4 * k ^ 2)) := by rw [← pow_add]
        _ ≤ 2 * 2 ^ (14 * (k ^ 2 + f * k + f)) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hreal : (2 : ℝ) ^ graphDegeneracy x.graph * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ k ≤
        2 * (2 : ℝ) ^ (14 * (k ^ 2 + f * k + f)) := by exact_mod_cast hnat
    have hmul1 : (2 : ℝ) ^ graphDegeneracy x.graph * ((max 1 (x.i + x.j) : ℕ) : ℝ) ^ k *
        (L + 1) ^ e1 ≤ 2 * (2 : ℝ) ^ (14 * (k ^ 2 + f * k + f)) * (L + 1) ^ E :=
      mul_le_mul hreal he1 (by positivity) (by positivity)
    have hmul3 : (L + 1) ^ e3 ≤
        (2 : ℝ) ^ (14 * (k ^ 2 + f * k + f)) * (L + 1) ^ E := by
      nlinarith [he3, hpow_ge1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]
    linarith
  · -- Large-`j` or invalid regime
    have hmul2 :
        (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) * (L + 1) ^ e2 ≤
        (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) * (L + 1) ^ E :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    have hmul3 : (L + 1) ^ e3 ≤
        (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) * (L + 1) ^ E := by
      nlinarith [he3, hpow_ge1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    have hpos : (0 : ℝ) ≤
        (2 : ℝ) ^ (14 * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) * (L + 1) ^ E := by
      positivity
    rw [Nat.cast_ofNat]
    linarith

/-- **Theorem 8 (`main.tex:545–547`)**, positive-`k` form (`main.tex:328`): on `BFVDPosK`
(`1 ≤ x.k`), \textsc{BFVD} is decidable in $O^*(2^{c (k^2 + \mathrm{fvn} \cdot k)})$ time with
zero standalone `+ \mathrm{fvn}` term in the exponent. -/
theorem bfvdPosK_decidableInTimeO_fvn :
    ∃ c e : ℕ, DecidableInTimeO BFVDPosK encBFVD
      (fun x => (2 : ℝ) ^ (c * (x.k ^ 2 + graphFVN x.graph * x.k)) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  obtain ⟨c, e1, hdec1⟩ := bfvd_decidableInTimeO_fvn
  have hp : ComputableInPolyTime (fun x : BFVDInstance => decide (1 ≤ x.k)) encBFVD encBool :=
    (binary_le.comp ((const (encOut := encNat) 1).prod
      (by fun_prop : ComputableInPolyTime BFVDInstance.k encBFVD encNat))).of_enc_eq fun _ => rfl
  obtain ⟨e2, hinter⟩ := hdec1.inter hp (fun _ => by positivity)
  have hset : { x : BFVDInstance | decide (1 ≤ x.k) = true } ∩ BFVD = BFVDPosK := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_true_eq, mem_BFVDPosK_iff]
  rw [hset] at hinter
  refine ⟨2 * c, max e1 e2, hinter.mono 2 (fun x => ?_) (fun _ => by positivity)⟩
  set L : ℝ := ((encBFVD x).length : ℝ)
  set E : ℕ := max e1 e2
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith [(Nat.cast_nonneg (encBFVD x).length : (0 : ℝ) ≤ L)]
  have he1 : (L + 1) ^ e1 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have he2 : (L + 1) ^ e2 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * c * (x.k ^ 2 + graphFVN x.graph * x.k)) :=
    one_le_pow₀ (by norm_num)
  split_ifs with h
  · have hk : 1 ≤ x.k := by simpa using h
    have hexp : c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph) ≤
        2 * c * (x.k ^ 2 + graphFVN x.graph * x.k) := by
      have hf : graphFVN x.graph ≤ graphFVN x.graph * x.k :=
        Nat.le_mul_of_pos_right _ hk
      calc c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)
          ≤ c * (2 * (x.k ^ 2 + graphFVN x.graph * x.k)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * c * (x.k ^ 2 + graphFVN x.graph * x.k) := by ring
    have hpow : (2 : ℝ) ^ (c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) ≤
        (2 : ℝ) ^ (2 * c * (x.k ^ 2 + graphFVN x.graph * x.k)) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hmul1 := mul_le_mul hpow he1 (by positivity) (by positivity)
    have hmul2 : (L + 1) ^ e2 ≤
        (2 : ℝ) ^ (2 * c * (x.k ^ 2 + graphFVN x.graph * x.k)) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]; linarith
  · have hmul2 : (L + 1) ^ e2 ≤
        (2 : ℝ) ^ (2 * c * (x.k ^ 2 + graphFVN x.graph * x.k)) * (L + 1) ^ E := by
      nlinarith [he2, hpow1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    have hpos : (0 : ℝ) ≤
        (2 : ℝ) ^ (2 * c * (x.k ^ 2 + graphFVN x.graph * x.k)) * (L + 1) ^ E := by positivity
    rw [Nat.cast_ofNat]; linarith

/-- Corollary of **Theorem 8 (`main.tex:545–547`)**: \textsc{BFVD} is fixed-parameter tractable
when parameterized by feedback vertex number plus solution size `graphFVN x.graph + x.k`. -/
theorem bfvd_mem_FPT_fvn_k :
    BFVD ∈ FPT encBFVD (fun x => graphFVN x.graph + x.k) := by
  obtain ⟨c, e, hdec⟩ := bfvd_decidableInTimeO_fvn
  refine ⟨fun p => 2 ^ (c * (p ^ 2 + p ^ 2 + p)), e,
    hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  set p := graphFVN x.graph + x.k
  have hexp : c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph) ≤
      c * (p ^ 2 + p ^ 2 + p) := by
    refine Nat.mul_le_mul_left c ?_
    have h1 : x.k ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : graphFVN x.graph * x.k ≤ p ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpow : (2 : ℝ) ^ (c * (x.k ^ 2 + graphFVN x.graph * x.k + graphFVN x.graph)) ≤
      ((2 ^ (c * (p ^ 2 + p ^ 2 + p)) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hmul := mul_le_mul_of_nonneg_right hpow
    (by positivity : (0 : ℝ) ≤ (((encBFVD x).length : ℝ) + 1) ^ e)
  rw [Nat.cast_one, one_mul]
  linarith

/-- **Corollary 9 (`main.tex:553–555`)**: For $i \ge 2$, \textsc{BFVD} is decidable in time
$O^*(2^{O(\mathrm{fvn}^2)})$ (since deleting an acyclic-inducing feedback vertex set leaves no
$K_{i,j}$ with $2 \le i \le j$, allowing a polynomial-time yes-answer whenever
$|D| \le k$ and otherwise bounding $k < 7 \cdot \mathrm{fvn}$). -/
theorem bfvdGe2_decidableInTimeO_fvn :
    ∃ c e : ℕ, DecidableInTimeO BFVDGe2 encBFVD
      (fun x => (2 : ℝ) ^ (c * graphFVN x.graph ^ 2) *
        (((encBFVD x).length : ℝ) + 1) ^ e) := by
  have hGraph : ComputableInPolyTime BFVDInstance.graph encBFVD encGraph := by fun_prop
  have hI : ComputableInPolyTime BFVDInstance.i encBFVD encNat := by fun_prop
  have hJ : ComputableInPolyTime BFVDInstance.j encBFVD encNat := by fun_prop
  have hK : ComputableInPolyTime BFVDInstance.k encBFVD encNat := by fun_prop
  have hDlen_b := unary_to_binary.comp
    ((length_list encNat).comp (computableInPolyTime_fvsApprox.comp hGraph))
  -- Valid `i ≥ 2` check `q x`: `2 ≤ i ≤ j`
  let q : BFVDInstance → Bool := fun x => decide (2 ≤ x.i) && decide (x.i ≤ x.j)
  have hq : ComputableInPolyTime q encBFVD encBool :=
    (bool_and.comp ((binary_le.comp ((const (encOut := encNat) 2).prod hI)).prod
      (binary_le.comp (hI.prod hJ)))).of_enc_eq fun _ => rfl
  -- Branch selector `p x`: `2 ≤ i ≤ j ∧ k < |fvsApprox G|`
  let p : BFVDInstance → Bool := fun x => q x && decide (x.k < (fvsApprox x.graph).length)
  have hp : ComputableInPolyTime p encBFVD encBool :=
    (bool_and.comp (hq.prod (binary_lt.comp (hK.prod hDlen_b)))).of_enc_eq fun _ => rfl
  obtain ⟨c1, e1, hdec1⟩ := bfvd_decidableInTimeO_fvn
  obtain ⟨e2, hdec2⟩ := decidableInTimeO_of_polyTime (A := { x | q x = true }) hq (fun _ => Iff.rfl)
  obtain ⟨e3, hcomb⟩ := decidableInTimeO_ite (A := BFVDGe2) hp hdec1 hdec2
    (fun _ => by positivity) (fun _ => by positivity)
    (fun x hpt => by
      have hqt : 2 ≤ x.i ∧ x.i ≤ x.j := by
        simpa [p, q, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
          (Bool.and_eq_true_iff.mp hpt).1
      rw [mem_BFVDGe2_iff]
      exact ⟨fun h => h.2, fun h => ⟨hqt.1, h⟩⟩)
    (fun x hpf => by
      simp only [p, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hpf
      rw [mem_BFVDGe2_iff, mem_BFVD_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        simp [q, hx.1, hx.2.2.1]
      · intro hqt
        have hq' : 2 ≤ x.i ∧ x.i ≤ x.j := by
          simpa [q, Bool.and_eq_true, decide_eq_true_eq] using hqt
        have hDle_k : (fvsApprox x.graph).length ≤ x.k := by
          rcases hpf with hqf | hle
          · rw [hqt] at hqf; cases hqf
          · exact hle
        refine ⟨hq'.1, by omega, hq'.2, ?_⟩
        obtain ⟨hDnd, hDmem, hDacyc, _⟩ := fvsApprox_spec x.graph
        rw [hasBFVDSolution_induced_iff_exists_list]
        exact ⟨fvsApprox x.graph, hDnd, hDmem, hDle_k,
          isBicliqueFree_of_isAcyclic hq'.1 hq'.2 hDacyc⟩)
  refine ⟨57 * c1, max e1 (max e2 e3), hcomb.mono 2 (fun x => ?_) (fun _ => by positivity)⟩
  set L : ℝ := ((encBFVD x).length : ℝ)
  set E : ℕ := max e1 (max e2 e3)
  have hL1 : (1 : ℝ) ≤ L + 1 := by linarith [(Nat.cast_nonneg (encBFVD x).length : (0 : ℝ) ≤ L)]
  have he1 : (L + 1) ^ e1 ≤ (L + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have he2 : (L + 1) ^ e2 ≤ (L + 1) ^ E :=
    pow_le_pow_right₀ hL1 ((le_max_left _ _).trans (le_max_right _ _))
  have he3 : (L + 1) ^ e3 ≤ (L + 1) ^ E :=
    pow_le_pow_right₀ hL1 ((le_max_right _ _).trans (le_max_right _ _))
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (57 * c1 * graphFVN x.graph ^ 2) :=
    one_le_pow₀ (by norm_num)
  split_ifs with hpt
  · have hlt : x.k < (fvsApprox x.graph).length := by
      simpa [p, Bool.and_eq_true, decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hpt).2
    obtain ⟨_, _, _, hDle⟩ := fvsApprox_spec x.graph
    set f := graphFVN x.graph
    have hf_pos : 1 ≤ f := by omega
    have hf_le_sq : f ≤ f ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left f (by omega)
    have hk_le : x.k ≤ 7 * f := by omega
    have hexp : c1 * (x.k ^ 2 + f * x.k + f) ≤ 57 * c1 * f ^ 2 := by
      have hksq : x.k ^ 2 ≤ 49 * f ^ 2 := by
        calc x.k ^ 2 ≤ (7 * f) ^ 2 := Nat.pow_le_pow_left hk_le 2
          _ = 49 * f ^ 2 := by ring
      have hfk : f * x.k ≤ 7 * f ^ 2 := by
        calc f * x.k ≤ f * (7 * f) := Nat.mul_le_mul_left f hk_le
          _ = 7 * f ^ 2 := by ring
      have hsum : x.k ^ 2 + f * x.k + f ≤ 57 * f ^ 2 := by omega
      calc c1 * (x.k ^ 2 + f * x.k + f) ≤ c1 * (57 * f ^ 2) := Nat.mul_le_mul_left c1 hsum
        _ = 57 * c1 * f ^ 2 := by ring
    have hpow : (2 : ℝ) ^ (c1 * (x.k ^ 2 + f * x.k + f)) ≤ (2 : ℝ) ^ (57 * c1 * f ^ 2) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hmul1 := mul_le_mul hpow he1 (by positivity) (by positivity)
    have hmul3 : (L + 1) ^ e3 ≤ (2 : ℝ) ^ (57 * c1 * f ^ 2) * (L + 1) ^ E := by
      nlinarith [he3, hpow_ge1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]
    linarith
  · have hmul2 : (L + 1) ^ e2 ≤ (2 : ℝ) ^ (57 * c1 * graphFVN x.graph ^ 2) * (L + 1) ^ E := by
      nlinarith [he2, hpow_ge1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    have hmul3 : (L + 1) ^ e3 ≤ (2 : ℝ) ^ (57 * c1 * graphFVN x.graph ^ 2) * (L + 1) ^ E := by
      nlinarith [he3, hpow_ge1, show (0 : ℝ) ≤ (L + 1) ^ E by positivity]
    rw [Nat.cast_ofNat]
    linarith

/-- **Corollary 9 (`main.tex:553–555`)** (`FPT` form): For $i \ge 2$, \textsc{BFVD} is
fixed-parameter tractable when parameterized by the feedback vertex number `graphFVN x.graph`
alone. -/
theorem bfvdGe2_mem_FPT_fvn :
    BFVDGe2 ∈ FPT encBFVD (fun x => graphFVN x.graph) := by
  obtain ⟨c, e, hdec⟩ := bfvdGe2_decidableInTimeO_fvn
  rw [mem_FPT]
  refine ⟨fun p => 2 ^ (c * p ^ 2), e, hdec.mono 1 (fun x => ?_) (fun _ => by positivity)⟩
  have hpow : (2 : ℝ) ^ (c * graphFVN x.graph ^ 2) =
      ((2 ^ (c * graphFVN x.graph ^ 2) : ℕ) : ℝ) := by push_cast; rfl
  rw [Nat.cast_one, one_mul, hpow]
  linarith

end Papers.arxiv_2308_00501
