module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.EntryRecovery
public import Papers.arxiv_2307_07222.SinglePathLabeling

import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Fault on the Separator $Q(\hat{H})$ and Incision Reduction (`FinQ`)

This module combines the Section 4.2 secondary single-path labeling (`SinglePathLabeling.lean`),
Corollary 1 (`Cor41.lean`), and the Claim 1 entry/exit recovery (`EntryRecovery.lean`) to prove
the exact characterization of `FTReachable G s t f` when $f \in Q(H_{tf})$ (`main.tex` Section 3.2,
lines 296--360).

## Main definitions

* `Papers.arxiv_2307_07222.DecompTree.incisionSet`, `DecompTree.incisionDigraph`,
  `DecompTree.incisionPath`, `DecompTree.incisionEmbed`: the incised piece subgraph
  $H^\circ \setminus (Q(H) \setminus V(P))$ together with its `SinglePathEmbed` along separator
  path $P \subseteq C(H)$.
* `Papers.arxiv_2307_07222.DecompTree.secLabelOf`: secondary Section 4.2 label at index `idx`
  of separator path `(DT.sepPaths htf)[j]`.
* `Papers.arxiv_2307_07222.checkSecPair`: pure-data check combining an entry candidate
  `(b, secLabel_b)` and an exit candidate `e` via `secondaryQuery`.

## Main results

* `Papers.arxiv_2307_07222.DecompTree.homeSepPos_rev_eq`: exact relation between `rev = false`
  and `rev = true` separator-path indices of a vertex `f`.
* `Papers.arxiv_2307_07222.checkSecPair_eq_true_iff`: exact equivalence between `checkSecPair`
  and fault-tolerant reachability in the incised graph.
* `Papers.arxiv_2307_07222.ftReachable_iff_fInQ`: complete Section 3.2 characterization of
  `FTReachable G s t f` when $f \in Q(H_{tf})$ and $H_{tf}$ is internal.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph TauCeti ChenYuPlanar

section IncisionEmbed

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Reversing a simple cycle in a simple graph yields a simple cycle. -/
private lemma isSimpleCycle_reverse {M : SimpleGraph V} {C : List V} (hC : IsSimpleCycle M C) :
    IsSimpleCycle M C.reverse := by
  refine ⟨List.nodup_reverse.mpr hC.1, by simpa using hC.2.1, fun i hi ↦ ?_⟩
  have hlen : 3 ≤ C.length := hC.2.1
  have hi' : i < C.length := by simpa using hi
  have h1 : C.reverse[i]'hi = C[C.length - 1 - i]'(by omega) := by
    rw [List.getElem_reverse]
  have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
  have h2 : C.reverse[(i + 1) % C.reverse.length]'(Nat.mod_lt _ (by omega)) =
      C[C.length - 1 - (i + 1) % C.length]'(by omega) := by
    have hidx : (i + 1) % C.reverse.length = (i + 1) % C.length := by rw [List.length_reverse]
    rw [List.getElem_reverse]
    congr 1; omega
  rw [h1, h2]
  by_cases hlast : i + 1 < C.length
  · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlast
    have hk : C.length - 1 - (i + 1) < C.length := by omega
    have hadj := (hC.2.2 (C.length - 1 - (i + 1)) hk).symm
    have hnext : (C.length - 1 - (i + 1) + 1) % C.length = C.length - 1 - i := by
      rw [show C.length - 1 - (i + 1) + 1 = C.length - 1 - i by omega,
        Nat.mod_eq_of_lt (by omega)]
    simpa only [hmod, hnext] using hadj
  · have hi_eq : i = C.length - 1 := by omega
    have hmod : (i + 1) % C.length = 0 := by
      rw [show i + 1 = C.length by omega, Nat.mod_self]
    have hadj := (hC.2.2 (C.length - 1) (by omega)).symm
    have h0 : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    have hi0 : C.length - 1 - i = 0 := by omega
    simpa only [hmod, Nat.sub_zero, h0, hi0] using hadj

/-- Vertex set of the incised piece subgraph `H^\circ \ (Q(H) \ V(P))` for separator path
`P = (DT.sepPaths htf)[j]`. -/
noncomputable def DecompTree.incisionSet [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j : ℕ) (hj : j < (DT.sepPaths htf).length) : Set V :=
  ((DT.interior htf : Set V) \ (DT.sepVerts htf : Set V)) ∪
    {v | v ∈ ((DT.sepPaths htf)[j]'hj).path.verts}

/-- Digraph induced by `G` on `DT.incisionSet htf j hj`. -/
noncomputable def DecompTree.incisionDigraph [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j : ℕ) (hj : j < (DT.sepPaths htf).length) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∈ DT.incisionSet htf j hj ∧ v ∈ DT.incisionSet htf j hj

/-- Separator path `P = (DT.sepPaths htf)[j]` viewed as a directed path inside
`DT.incisionDigraph htf j hj`. -/
noncomputable def DecompTree.incisionPath [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j : ℕ) (hj : j < (DT.sepPaths htf).length) :
    DirectedPath (DT.incisionDigraph htf j hj) where
  verts := ((DT.sepPaths htf)[j]'hj).path.verts
  nodup := ((DT.sepPaths htf)[j]'hj).path.nodup
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact ⟨List.isChain_iff_getElem.mp ((DT.sepPaths htf)[j]'hj).path.chain i hi,
      Or.inr (List.getElem_mem (by omega)), Or.inr (List.getElem_mem hi)⟩

lemma DecompTree.incisionPath_verts [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j : ℕ) (hj : j < (DT.sepPaths htf).length) :
    (DT.incisionPath htf j hj).verts = ((DT.sepPaths htf)[j]'hj).path.verts := by
  rfl

lemma DecompTree.incisionSet_subset_interior [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j : ℕ) (hj : j < (DT.sepPaths htf).length) :
    DT.incisionSet htf j hj ⊆ (DT.interior htf : Set V) := by
  rintro v (⟨hv, _⟩ | hv)
  · exact hv
  · exact DT.sepVerts_subset_interior htf (((DT.sepPaths htf)[j]'hj).subset_sepVerts v hv)

/-- Construct the Section 4.2 `SinglePathEmbed` for the incised piece digraph
`DT.incisionDigraph htf j hj` along separator path `P = (DT.sepPaths htf)[j]`, using the
fundamental cycle `C(htf)` (or `C(htf).reverse`). -/
noncomputable def DecompTree.incisionEmbed [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {C : List V} (hC : DT.nodeCycle htf = some C)
    {j : ℕ} (hj : j < (DT.sepPaths htf).length) :
    SinglePathEmbed (DT.incisionDigraph htf j hj) (DT.incisionPath htf j hj) :=
  let hex := ((DT.sepPaths htf)[j]'hj).embed_in_cycle C hC
  let C' := hex.choose
  let off := hex.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec
  { M := Tri.M
    le_M := fun u v huv ↦ by
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
      exact Tri.le_M (by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨huv.1, huv.2.imp (fun h ↦ h.1) (fun h ↦ h.1)⟩)
    ν := Tri.D.ν
    γ := Tri.edgePath
    planar := Tri.D.planar
    C := C'
    hC := by
      dsimp only [C']
      have hSC := (DT.nodeCycle_spec hC).choose_spec.choose_spec.choose_spec.choose_spec.2.1
      rcases hspec.1 with h1 | h2
      · rw [h1]; exact hSC
      · rw [h2]; exact isSimpleCycle_reverse hSC
    off := off
    strict_len := hspec.2.1
    sub_C := hspec.2.2.1
    get_eq := fun i hi ↦ by
      rw [DecompTree.incisionPath_verts] at hi
      have hsub := hspec.2.2.1
      exact hspec.2.2.2 i hi (by omega)
    avoid_rest := fun u v huv ↦ by
      have hC'_mem : ∀ w, w ∈ C' → w ∈ C := by
        intro w hw
        dsimp only [C'] at hw
        rcases hspec.1 with h1 | h2
        · rwa [h1] at hw
        · exact List.mem_reverse.mp (h2 ▸ hw)
      have hpoint : ∀ w, w ∈ DT.incisionSet htf j hj →
          w ∈ (DT.incisionPath htf j hj).verts ∨ w ∉ C' := by
        intro w hw
        rcases hw with ⟨hw_int, hw_nsep⟩ | hw_P
        · right
          intro hwC'
          exact hw_nsep ((DT.mem_sepVerts_iff_of_nodeCycle hC).mpr ⟨hw_int, hC'_mem w hwC'⟩)
        · exact Or.inl hw_P
      exact ⟨hpoint u huv.2.1, hpoint v huv.2.2⟩ }

/-- Fault-tolerant reachability in `DT.incisionDigraph htf j hj` coincides with reachability in `G`
restricted to `DT.incisionSet htf j hj \ {f}` for endpoints in `DT.incisionSet htf j hj`. -/
lemma ftReachable_incision_iff [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {j : ℕ} (hj : j < (DT.sepPaths htf).length) {x y f : V}
    (hx : x ∈ DT.incisionSet htf j hj) (_hy : y ∈ DT.incisionSet htf j hj) :
    FTReachable (DT.incisionDigraph htf j hj) x y f ↔
      ReachableIn G (DT.incisionSet htf j hj \ {f}) x y := by
  rw [ftReachable_iff, reachableIn_iff_exists_list, reachableIn_iff_exists_list]
  constructor
  · rintro ⟨l, hch, hh, hl, hS⟩
    refine ⟨l, ?_, hh, hl, fun v hv ↦ ?_⟩
    · rw [List.isChain_iff_getElem] at hch ⊢
      exact fun i hi ↦ (hch i hi).1
    · refine ⟨?_, hS v hv⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      by_cases hlen : l.length = 1
      · have hk0 : k = 0 := by omega
        subst hk0
        have hne : l ≠ [] := fun h ↦ by simp [h] at hlen
        have hhead : l[0]'hk = x := by
          have h0 := List.head_eq_getElem_zero hne
          have hh' := Option.some.inj (hh.symm.trans (List.head?_eq_some_head hne))
          exact h0.symm.trans hh'.symm
        exact hhead ▸ hx
      · by_cases hk0 : k + 1 < l.length
        · exact (List.isChain_iff_getElem.mp hch k hk0).2.1
        · have hpos : 0 < k := by omega
          have h1 := (List.isChain_iff_getElem.mp hch (k - 1) (by omega)).2.2
          simpa [Nat.sub_add_cancel hpos] using h1
  · rintro ⟨l, hch, hh, hl, hS⟩
    refine ⟨l, ?_, hh, hl, fun v hv ↦ (hS v hv).2⟩
    rw [List.isChain_iff_getElem] at hch ⊢
    intro i hi
    exact ⟨hch i hi, (hS _ (List.getElem_mem (by omega))).1, (hS _ (List.getElem_mem hi)).1⟩

/-- Default empty `SecondaryVertexLabel` used off-domain. -/
def emptySecondaryLabel : SecondaryVertexLabel :=
  ⟨0, [], [], none, none, none, none⟩

/-- Section 4.2 secondary label at index `idx` of separator path `(DT.sepPaths htf)[j]` inside the
incised piece graph `DT.incisionDigraph htf j hj`. -/
noncomputable def DecompTree.secLabelOf [Finite V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j idx : ℕ) : SecondaryVertexLabel := by
  classical
  exact if hC : ∃ C, DT.nodeCycle htf = some C then
    if hj : j < (DT.sepPaths htf).length then
      if hidx : idx < ((DT.sepPaths htf)[j]'hj).path.verts.length then
        secondaryLabel (DT.incisionEmbed hC.choose_spec hj) idx
          (by rw [DecompTree.incisionPath_verts]; exact hidx)
      else emptySecondaryLabel
    else emptySecondaryLabel
  else emptySecondaryLabel

lemma DecompTree.secLabelOf_eq [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {C : List V} (hC : DT.nodeCycle htf = some C)
    {j idx : ℕ} (hj : j < (DT.sepPaths htf).length)
    (hidx : idx < ((DT.sepPaths htf)[j]'hj).path.verts.length) :
    DT.secLabelOf htf j idx = secondaryLabel (DT.incisionEmbed hC hj) idx
      (by rw [DecompTree.incisionPath_verts]; exact hidx) := by
  have hex : ∃ C', DT.nodeCycle htf = some C' := ⟨C, hC⟩
  have hidx' : idx < (DT.incisionPath htf j hj).verts.length := by
    rw [DecompTree.incisionPath_verts]; exact hidx
  dsimp only [DecompTree.secLabelOf]
  rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hj),
    dite_eq_left_of_eq_true (eq_true hidx)]
  have hcast : ∀ (C₁ C₂ : List V) (h1 : DT.nodeCycle htf = some C₁)
      (h2 : DT.nodeCycle htf = some C₂),
      secondaryLabel (DT.incisionEmbed h1 hj) idx hidx' =
        secondaryLabel (DT.incisionEmbed h2 hj) idx hidx' := by
    intro C₁ C₂ h1 h2
    have heq : C₁ = C₂ := Option.some.inj (h1.symm.trans h2)
    subst heq; rfl
  exact hcast hex.choose C hex.choose_spec hC

/-- Explicit length and value bounds on `DT.secLabelOf htf j idx` in terms of `Fintype.card V`. -/
lemma DecompTree.secLabelOf_bounds [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (htf : PieceId) (j idx : ℕ) :
    let l := DT.secLabelOf htf j idx
    let N := Fintype.card V
    l.idx ≤ N ∧ l.auxFwd.length ≤ Nat.log 2 N + 1 ∧ l.auxRev.length ≤ Nat.log 2 N + 1 ∧
    (∀ p ∈ l.auxFwd, p.1.1 ≤ N ∧ p.1.2 ≤ N ∧ ∀ d, p.2 = some d → d.1 ≤ N ∧ d.2 ≤ N) ∧
    (∀ p ∈ l.auxRev, p.1.1 ≤ N ∧ p.1.2 ≤ N ∧ ∀ d, p.2 = some d → d.1 ≤ N ∧ d.2 ≤ N) ∧
    (∀ c ∈ [l.bypassLeft, l.bypassRight, l.bywayLeft, l.bywayRight], ∀ e, c = some e →
      e.testEnd ≤ N ∧ (∀ a, e.firstBefore = some a → a ≤ N) ∧
      (∀ a, e.firstAfter = some a → a ≤ N)) := by
  dsimp only [DecompTree.secLabelOf]
  split_ifs with hC hj hidx
  · have hlen : (DT.incisionPath htf j hj).verts.length ≤ Fintype.card V :=
      (DT.incisionPath htf j hj).nodup.length_le_card
    have hlog : Nat.log 2 (DT.incisionPath htf j hj).verts.length ≤ Nat.log 2 (Fintype.card V) :=
      Nat.log_mono_right hlen
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      secondaryLabel_bounds (DT.incisionEmbed hC.choose_spec hj)
        (by rw [DecompTree.incisionPath_verts]; exact hidx)
    refine ⟨le_trans h1 hlen, by omega, by omega, fun p hp ↦ ?_, fun p hp ↦ ?_, fun c hc e he ↦ ?_⟩
    · obtain ⟨a, b, hd⟩ := h4 p hp
      exact ⟨le_trans a hlen, le_trans b hlen, fun d h ↦
        ⟨le_trans (hd d h).1 hlen, le_trans (hd d h).2 hlen⟩⟩
    · obtain ⟨a, b, hd⟩ := h5 p hp
      exact ⟨le_trans a hlen, le_trans b hlen, fun d h ↦
        ⟨le_trans (hd d h).1 hlen, le_trans (hd d h).2 hlen⟩⟩
    · obtain ⟨a, hb, ha⟩ := h6 c hc e he
      exact ⟨le_trans a hlen, fun x hx ↦ le_trans (hb x hx) hlen,
        fun x hx ↦ le_trans (ha x hx) hlen⟩
  · simp [emptySecondaryLabel]
  · simp [emptySecondaryLabel]
  · simp [emptySecondaryLabel]

/-- Pure-data Section 3.2/4.2 reachability check between an entry candidate `(b, secLabel_b)` and
an exit candidate `e` along `P` avoiding `f` at position `fi`. -/
@[expose] def checkSecPair (fi : ℕ) (lfSec : SecondaryVertexLabel)
    (bCand : Option (ℕ × SecondaryVertexLabel)) (eCand : Option ℕ) : Bool :=
  match bCand, eCand with
  | some (_, lbSec), some e =>
    optLeBool (secondaryQuery lbSec lfSec (decide (fi < e))) (some e)
  | _, _ => false

/-- Exact correctness of `checkSecPair` for valid distinct indices `b ≠ fi`, `e ≠ fi` on `P`. -/
lemma checkSecPair_eq_true_iff [Finite V] (DT : DecompTree Tri T Finset.univ)
    {htf : PieceId} {C : List V} (hC : DT.nodeCycle htf = some C)
    {j b e fi : ℕ} (hj : j < (DT.sepPaths htf).length)
    (hb : b < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (he : e < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (hfi : fi < ((DT.sepPaths htf)[j]'hj).path.verts.length)
    (hbf : b ≠ fi) (hef : e ≠ fi) :
    let P := ((DT.sepPaths htf)[j]'hj).path
    checkSecPair fi (DT.secLabelOf htf j fi) (some (b, DT.secLabelOf htf j b)) (some e) = true ↔
      FTReachable (DT.incisionDigraph htf j hj) (P.verts[b]'hb) (P.verts[e]'he)
        (P.verts[fi]'hfi) := by
  dsimp only [checkSecPair]
  set G₀ := DT.incisionDigraph htf j hj
  set P₀ := DT.incisionPath htf j hj
  have hb' : b < P₀.verts.length := by rw [DecompTree.incisionPath_verts]; exact hb
  have he' : e < P₀.verts.length := by rw [DecompTree.incisionPath_verts]; exact he
  have hfi' : fi < P₀.verts.length := by rw [DecompTree.incisionPath_verts]; exact hfi
  rw [DT.secLabelOf_eq hC hj hb, DT.secLabelOf_eq hC hj hfi,
    secondaryQuery_correct (DT.incisionEmbed hC hj) hb' hfi' hbf (decide (fi < e)),
    optLeBool_eq_true_iff, OptLe_iff]
  by_cases hfe : fi < e
  · simp only [hfe, decide_true, ↓reduceIte]
    constructor
    · rintro ⟨q, e', hfa, heq_e, hqe⟩
      rcases Option.some.inj heq_e with rfl
      obtain ⟨hq_lt, hfq, hbq, _⟩ := (firstAfterFT_eq_some_iff hfi').mp hfa
      have hqe_ft : FTReachable G₀ (P₀.verts[q]'hq_lt) (P₀.verts[e]'he') (P₀.verts[fi]'hfi') := by
        rw [ftReachable_iff]
        refine P₀.reachableIn_of_le hqe he' fun m hm hqm _ heq ↦ ?_
        have hmi : m = fi := (List.Nodup.getElem_inj_iff P₀.nodup).mp heq
        omega
      exact ftReachable_iff.mpr ((ftReachable_iff.mp hbq).trans (ftReachable_iff.mp hqe_ft))
    · intro hreach
      cases hfa : firstAfterFT G₀ P₀ (P₀.verts[b]'hb') fi hfi' with
      | none => exact ((firstAfterFT_eq_none_iff hfi').mp hfa e he' hfe hreach).elim
      | some q =>
        have hqe := ((firstAfterFT_eq_some_iff hfi').mp hfa).2.2.2 e he' hfe hreach
        exact ⟨q, e, rfl, rfl, hqe⟩
  · have hef' : e < fi := by omega
    simp only [hfe, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨q, e', hfb, heq_e, hqe⟩
      rcases Option.some.inj heq_e with rfl
      obtain ⟨hq_lt, hqf, hbq, _⟩ := (firstBeforeFT_eq_some_iff hfi').mp hfb
      have hqe_ft : FTReachable G₀ (P₀.verts[q]'hq_lt) (P₀.verts[e]'he') (P₀.verts[fi]'hfi') := by
        rw [ftReachable_iff]
        refine P₀.reachableIn_of_le hqe he' fun m hm _ hme heq ↦ ?_
        have hmi : m = fi := (List.Nodup.getElem_inj_iff P₀.nodup).mp heq
        omega
      exact ftReachable_iff.mpr ((ftReachable_iff.mp hbq).trans (ftReachable_iff.mp hqe_ft))
    · intro hreach
      cases hfb : firstBeforeFT G₀ P₀ (P₀.verts[b]'hb') fi hfi' with
      | none => exact ((firstBeforeFT_eq_none_iff hfi').mp hfb e he' hef' hreach).elim
      | some q =>
        have hqe := ((firstBeforeFT_eq_some_iff hfi').mp hfb).2.2.2 e he' hef' hreach
        exact ⟨q, e, rfl, rfl, hqe⟩

end IncisionEmbed

section HomeSepPosRevAndSeparation

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Relating `DT.homeSepPos true f` (reversed path) to `DT.homeSepPos false f` (forward path):
the separator path index `j` is identical, and the position reverses to `L - 1 - fi`. -/
lemma DecompTree.homeSepPos_rev_eq [Finite V] (DT : DecompTree Tri T Finset.univ) (f : V) :
    let htf := DT.home f
    let j := (DT.homeSepPos false f).1
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
    (DT.homeSepPos true f).1 = j ∧
    (DT.homeSepPos true f).2 =
      ((DT.sepPaths htf)[j]'hj).path.verts.length - 1 - (DT.homeSepPos false f).2 := by
  dsimp only
  let htf := DT.home f
  let j0 := (DT.homeSepPos false f).1
  let fi0 := (DT.homeSepPos false f).2
  have hj0 : j0 < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  have hfi0_lt : fi0 < ((DT.sepPaths htf)[j0]'hj0).path.verts.length := by
    simpa [dirPath_verts_false] using (DT.homeSepPos_spec false f).choose_spec.choose
  have hfi0_eq : ((DT.sepPaths htf)[j0]'hj0).path.verts[fi0]'hfi0_lt = f := by
    simpa [dirPath_verts_false] using (DT.homeSepPos_spec false f).choose_spec.choose_spec
  let j1 := (DT.homeSepPos true f).1
  let fi1 := (DT.homeSepPos true f).2
  have hj1 : j1 < (DT.sepPaths htf).length := (DT.homeSepPos_spec true f).choose
  have hfi1_lt' : fi1 < (dirPath ((DT.sepPaths htf)[j1]'hj1).path true).verts.length :=
    (DT.homeSepPos_spec true f).choose_spec.choose
  have hfi1_eq' : (dirPath ((DT.sepPaths htf)[j1]'hj1).path true).verts[fi1]'hfi1_lt' = f :=
    (DT.homeSepPos_spec true f).choose_spec.choose_spec
  have hfj0 : f ∈ ((DT.sepPaths htf)[j0]'hj0).path.verts := hfi0_eq ▸ List.getElem_mem hfi0_lt
  have hfj1 : f ∈ ((DT.sepPaths htf)[j1]'hj1).path.verts :=
    (mem_dirPath_verts (rev := true)).mp (hfi1_eq' ▸ List.getElem_mem hfi1_lt')
  have hj_eq : j1 = j0 := by
    by_contra hne
    exact DT.sepPaths_pairwise_disjoint (DT.home_mem_allPieces f) hj1 hj0 hne hfj1 hfj0
  refine ⟨hj_eq, ?_⟩
  have hfi1_lt : fi1 < ((DT.sepPaths htf)[j0]'hj0).path.verts.length := by
    have h1 := hfi1_lt'
    rw [dirPath_verts_true, List.length_reverse] at h1
    simpa only [hj_eq] using h1
  have hcast : ∀ (a b : ℕ) (_ : a = b) (ha : a < (DT.sepPaths htf).length)
      (hb : b < (DT.sepPaths htf).length)
      (k : ℕ) (hka : k < (dirPath ((DT.sepPaths htf)[a]'ha).path true).verts.length)
      (hkb : k < (dirPath ((DT.sepPaths htf)[b]'hb).path true).verts.length),
      (dirPath ((DT.sepPaths htf)[a]'ha).path true).verts[k]'hka =
      (dirPath ((DT.sepPaths htf)[b]'hb).path true).verts[k]'hkb := by
    rintro a _ rfl _ _ k _ _; rfl
  have hfi1_eq0 : (dirPath ((DT.sepPaths htf)[j0]'hj0).path true).verts[fi1]'(by
      rw [dirPath_verts_true, List.length_reverse]; exact hfi1_lt) = f :=
    (hcast j1 j0 hj_eq hj1 hj0 fi1 hfi1_lt' _).symm.trans hfi1_eq'
  simp only [dirPath_verts_true, List.getElem_reverse] at hfi1_eq0
  have hidx_eq : ((DT.sepPaths htf)[j0]'hj0).path.verts.length - 1 - fi1 = fi0 :=
    (List.Nodup.getElem_inj_iff ((DT.sepPaths htf)[j0]'hj0).path.nodup).mp
      (hfi1_eq0.trans hfi0_eq.symm)
  dsimp only [htf, j0, fi0, fi1] at hidx_eq hfi1_lt hfi0_lt ⊢
  omega

/-- Any directed walk inside `DT.interior htf \ DT.sepVerts htf` starting in a child interior
`DT.interior (htf ++ [b])` stays completely inside `DT.interior (htf ++ [b])`. -/
lemma DecompTree.walk_stays_in_child_interior_of_head [Finite V]
    (DT : DecompTree Tri T Finset.univ) {htf : PieceId}
    (hhtf : htf ∈ DT.allPieces) (hnl : DT.isLeaf htf = false) (b : Bool)
    {l : List V} (hch : l.IsChain G.Adj) (hne : l ≠ [])
    (hhead : l.head hne ∈ DT.interior (htf ++ [b]))
    (havoid : ∀ v ∈ l, v ∈ DT.interior htf ∧ v ∉ DT.sepVerts htf) :
    ∀ v ∈ l, v ∈ DT.interior (htf ++ [b]) := by
  intro v hv
  by_contra hnot
  obtain ⟨kv, hkv, rfl⟩ := List.getElem_of_mem hv
  have hcb_all : htf ++ [b] ∈ DT.allPieces := DT.child_mem_allPieces_of_not_isLeaf hhtf hnl b
  obtain ⟨k, hk, _, hk_bdry, _⟩ :=
    DT.walk_first_exit_mem_bdry hcb_all hch hne hhead ⟨kv, hkv, hnot⟩
  obtain ⟨hk_int, hk_nsep⟩ := havoid _ (List.getElem_mem hk)
  have hk_pre : htf <+: DT.home (l[k]'hk) := DT.prefix_home_of_mem_interior hhtf hk_int
  have hk_strict := mem_strictAncestors_iff.mp ((DT.mem_bdry_iff_home_strictPrefix hcb_all).mp
    hk_bdry).2
  have hk_len : (DT.home (l[k]'hk)).length ≤ htf.length := by
    have h1 := hk_strict.1.length_le
    have h2 : (DT.home (l[k]'hk)).length ≠ (htf ++ [b]).length :=
      fun heq ↦ hk_strict.2 (List.IsPrefix.eq_of_length hk_strict.1 heq)
    simp only [List.length_append, List.length_singleton] at h1 h2
    omega
  have hk_home : DT.home (l[k]'hk) = htf :=
    (List.IsPrefix.eq_of_length hk_pre (le_antisymm hk_pre.length_le hk_len)).symm
  exact hk_nsep (hk_home ▸ DT.mem_sepVerts_home (l[k]'hk))

/-- Symmetric version: any directed walk inside `DT.interior htf \ DT.sepVerts htf` ending in a
child interior `DT.interior (htf ++ [b])` stays completely inside `DT.interior (htf ++ [b])`. -/
lemma DecompTree.walk_stays_in_child_interior_of_last [Finite V]
    (DT : DecompTree Tri T Finset.univ) {htf : PieceId}
    (hhtf : htf ∈ DT.allPieces) (hnl : DT.isLeaf htf = false) (b : Bool)
    {l : List V} (hch : l.IsChain G.Adj) (hne : l ≠ [])
    (hlast : l.getLast hne ∈ DT.interior (htf ++ [b]))
    (havoid : ∀ v ∈ l, v ∈ DT.interior htf ∧ v ∉ DT.sepVerts htf) :
    ∀ v ∈ l, v ∈ DT.interior (htf ++ [b]) := by
  intro v hv
  by_contra hnot
  obtain ⟨kv, hkv, rfl⟩ := List.getElem_of_mem hv
  have hcb_all : htf ++ [b] ∈ DT.allPieces := DT.child_mem_allPieces_of_not_isLeaf hhtf hnl b
  obtain ⟨k, hk, _, hk_bdry, _⟩ :=
    DT.walk_last_entry_mem_bdry hcb_all hch hne hlast ⟨kv, hkv, hnot⟩
  obtain ⟨hk_int, hk_nsep⟩ := havoid _ (List.getElem_mem hk)
  have hk_pre : htf <+: DT.home (l[k]'hk) := DT.prefix_home_of_mem_interior hhtf hk_int
  have hk_strict := mem_strictAncestors_iff.mp ((DT.mem_bdry_iff_home_strictPrefix hcb_all).mp
    hk_bdry).2
  have hk_len : (DT.home (l[k]'hk)).length ≤ htf.length := by
    have h1 := hk_strict.1.length_le
    have h2 : (DT.home (l[k]'hk)).length ≠ (htf ++ [b]).length :=
      fun heq ↦ hk_strict.2 (List.IsPrefix.eq_of_length hk_strict.1 heq)
    simp only [List.length_append, List.length_singleton] at h1 h2
    omega
  have hk_home : DT.home (l[k]'hk) = htf :=
    (List.IsPrefix.eq_of_length hk_pre (le_antisymm hk_pre.length_le hk_len)).symm
  exact hk_nsep (hk_home ▸ DT.mem_sepVerts_home (l[k]'hk))

end HomeSepPosRevAndSeparation

section FInQCharacterization

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Compute the two entry candidates `(b_1, b_2)` (with `SecondaryVertexLabel` payloads) of `s`
onto separator path `P = (DT.sepPaths htf)[j]` for Section 3.2:
* if `DT.home s = htf` and `s` lies on path `j`, returns `(some (si, sec_s), none)`;
* if `htf ++ [b_s] <+: DT.home s`, returns `(firstIntDisj < fi, firstIntDisjAfter > fi)` in
  `DT.interior (htf ++ [b_s])`;
* otherwise returns `(none, none)`. -/
noncomputable def fInQEntryCands [Finite V] (DT : DecompTree Tri T Finset.univ)
    (s f : V) : Option (ℕ × SecondaryVertexLabel) × Option (ℕ × SecondaryVertexLabel) :=
  let htf := DT.home f
  let j := (DT.homeSepPos false f).1
  let fi := (DT.homeSepPos false f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  let P := ((DT.sepPaths htf)[j]'hj).path
  if DT.home s = htf then
    if (DT.homeSepPos false s).1 = j then
      let si := (DT.homeSepPos false s).2
      (some (si, DT.secLabelOf htf j si), none)
    else (none, none)
  else
    if hlen : htf.length < (DT.home s).length then
      let b_s := (DT.home s)[htf.length]'hlen
      let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
      let b1 := match firstIntDisj G U s P with
        | none => none
        | some i => if i < fi then some (i, DT.secLabelOf htf j i) else none
      let b2 := (firstIntDisjAfter G U s P fi).map fun i ↦ (i, DT.secLabelOf htf j i)
      (b1, b2)
    else (none, none)

/-- Compute the two exit candidates `(e_1, e_2)` of `t` on separator path
`P = (DT.sepPaths htf)[j]` for Section 3.2:
* if `DT.home t = htf` and `t` lies on path `j`, returns `(some ti, none)`;
* if `htf ++ [b_t] <+: DT.home t`, queries `firstIntDisj` / `firstIntDisjAfter` on `dirPath P true`
  in `dirDigraph G true` and maps indices back via `L - 1 - r` to obtain the maximum `< fi` and
  maximum `> fi` indices reaching `t` through `DT.interior (htf ++ [b_t])`;
* otherwise returns `(none, none)`. -/
noncomputable def fInQExitCands [Finite V] (DT : DecompTree Tri T Finset.univ)
    (t f : V) : Option ℕ × Option ℕ :=
  let htf := DT.home f
  let j := (DT.homeSepPos false f).1
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  let P := ((DT.sepPaths htf)[j]'hj).path
  let L := P.verts.length
  let fi_rev := (DT.homeSepPos true f).2
  if DT.home t = htf then
    if (DT.homeSepPos false t).1 = j then
      (some (DT.homeSepPos false t).2, none)
    else (none, none)
  else
    if hlen : htf.length < (DT.home t).length then
      let b_t := (DT.home t)[htf.length]'hlen
      let U : Set V := (DT.interior (htf ++ [b_t]) : Set V)
      let Pe := dirPath P true
      let e_after := match firstIntDisj (dirDigraph G true) U t Pe with
        | none => none
        | some r => if r < fi_rev then some (L - 1 - r) else none
      let e_before := (firstIntDisjAfter (dirDigraph G true) U t Pe fi_rev).map fun r ↦ L - 1 - r
      (e_before, e_after)
    else (none, none)

lemma fInQEntryCands_eq [Finite V] (DT : DecompTree Tri T Finset.univ) (s f : V) :
    fInQEntryCands DT s f =
      let htf := DT.home f
      let j := (DT.homeSepPos false f).1
      let fi := (DT.homeSepPos false f).2
      have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
      let P := ((DT.sepPaths htf)[j]'hj).path
      if DT.home s = htf then
        if (DT.homeSepPos false s).1 = j then
          let si := (DT.homeSepPos false s).2
          (some (si, DT.secLabelOf htf j si), none)
        else (none, none)
      else
        if hlen : htf.length < (DT.home s).length then
          let b_s := (DT.home s)[htf.length]'hlen
          let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
          let b1 := match firstIntDisj G U s P with
            | none => none
            | some i => if i < fi then some (i, DT.secLabelOf htf j i) else none
          let b2 := (firstIntDisjAfter G U s P fi).map fun i ↦ (i, DT.secLabelOf htf j i)
          (b1, b2)
        else (none, none) := by rfl

lemma fInQExitCands_eq [Finite V] (DT : DecompTree Tri T Finset.univ) (t f : V) :
    fInQExitCands DT t f =
      let htf := DT.home f
      let j := (DT.homeSepPos false f).1
      have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
      let P := ((DT.sepPaths htf)[j]'hj).path
      let L := P.verts.length
      let fi_rev := (DT.homeSepPos true f).2
      if DT.home t = htf then
        if (DT.homeSepPos false t).1 = j then
          (some (DT.homeSepPos false t).2, none)
        else (none, none)
      else
        if hlen : htf.length < (DT.home t).length then
          let b_t := (DT.home t)[htf.length]'hlen
          let U : Set V := (DT.interior (htf ++ [b_t]) : Set V)
          let Pe := dirPath P true
          let e_after := match firstIntDisj (dirDigraph G true) U t Pe with
            | none => none
            | some r => if r < fi_rev then some (L - 1 - r) else none
          let e_before :=
            (firstIntDisjAfter (dirDigraph G true) U t Pe fi_rev).map fun r ↦ L - 1 - r
          (e_before, e_after)
        else (none, none) := by rfl

private lemma homeSepPos_false_spec [Finite V] (DT : DecompTree Tri T Finset.univ) (f : V) :
    let htf := DT.home f
    let j := (DT.homeSepPos false f).1
    let fi := (DT.homeSepPos false f).2
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
    ∃ hfi_lt : fi < ((DT.sepPaths htf)[j]'hj).path.verts.length,
      ((DT.sepPaths htf)[j]'hj).path.verts[fi]'hfi_lt = f :=
  ⟨by simpa [dirPath_verts_false] using (DT.homeSepPos_spec false f).choose_spec.choose,
   by simpa [dirPath_verts_false] using (DT.homeSepPos_spec false f).choose_spec.choose_spec⟩

/-- Soundness of every entry candidate `(b, sec)` returned by `fInQEntryCands`: `b ≠ fi`,
`sec = DT.secLabelOf htf j b`, and `s` reaches `P[b]` in `G \ {f}`. -/
private lemma fInQEntryCands_sound [Finite V] (DT : DecompTree Tri T Finset.univ)
    {s f : V} (hnl : DT.isLeaf (DT.home f) = false) (hs_pre : DT.home f <+: DT.home s)
    (hsf : s ≠ f) :
    let htf := DT.home f
    let j := (DT.homeSepPos false f).1
    let fi := (DT.homeSepPos false f).2
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
    let P := ((DT.sepPaths htf)[j]'hj).path
    ∀ c, (c = (fInQEntryCands DT s f).1 ∨ c = (fInQEntryCands DT s f).2) →
      ∀ b sec, c = some (b, sec) →
        ∃ hb : b < P.verts.length, b ≠ fi ∧ sec = DT.secLabelOf htf j b ∧
          FTReachable G s (P.verts[b]'hb) f := by
  dsimp only
  let htf := DT.home f; let j := (DT.homeSepPos false f).1; let fi := (DT.homeSepPos false f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  obtain ⟨hfi_lt, hfi_eq⟩ := homeSepPos_false_spec DT f
  let P := ((DT.sepPaths htf)[j]'hj).path
  intro c hc b sec hsome
  dsimp only [fInQEntryCands] at hc
  by_cases hs_eq : DT.home s = htf
  · simp only [show DT.home s = DT.home f from hs_eq, ↓reduceIte] at hc
    split_ifs at hc with hjs
    · rcases hc with h1 | h2
      · rw [h1] at hsome
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
        have hjs_lt : (DT.homeSepPos false s).1 < (DT.sepPaths (DT.home s)).length :=
          (DT.homeSepPos_spec false s).choose
        let Ps := ((DT.sepPaths (DT.home s))[(DT.homeSepPos false s).1]'hjs_lt).path
        have hsi_lt' : (DT.homeSepPos false s).2 < Ps.verts.length := by
          simpa [Ps, dirPath_verts_false] using (DT.homeSepPos_spec false s).choose_spec.choose
        have hsi_eq' : Ps.verts[(DT.homeSepPos false s).2]'hsi_lt' = s := by
          simpa [Ps, dirPath_verts_false] using (DT.homeSepPos_spec false s).choose_spec.choose_spec
        have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a₁ a₂ : ℕ) (_ : a₁ = a₂)
            (ha₁ : a₁ < (DT.sepPaths p₁).length) (ha₂ : a₂ < (DT.sepPaths p₂).length),
            ((DT.sepPaths p₁)[a₁]'ha₁).path.verts = ((DT.sepPaths p₂)[a₂]'ha₂).path.verts := by
          rintro p _ rfl a _ rfl _ _; rfl
        have hverts_eq : Ps.verts = P.verts :=
          hcast (DT.home s) htf hs_eq (DT.homeSepPos false s).1 j hjs hjs_lt hj
        have hsi_lt : (DT.homeSepPos false s).2 < P.verts.length := hverts_eq ▸ hsi_lt'
        have hsi_eq : P.verts[(DT.homeSepPos false s).2]'hsi_lt = s := by
          have hget : ∀ (l₁ l₂ : List V) (_ : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
              (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by rintro l _ rfl _ _ _; rfl
          exact (hget _ _ hverts_eq _ hsi_lt' hsi_lt).symm.trans hsi_eq'
        refine ⟨hsi_lt, ?_, rfl, ?_⟩
        · intro heq
          apply hsf
          rw [← hsi_eq, ← hfi_eq]; congr 1
        · rw [hsi_eq]; exact ftReachable_iff.mpr (reachableIn_refl hsf)
      · rw [h2] at hsome; cases hsome
    · rcases hc with h1 | h2
      · rw [h1] at hsome; cases hsome
      · rw [h2] at hsome; cases hsome
  · simp only [show DT.home s ≠ DT.home f from hs_eq, ↓reduceIte] at hc
    have hlen : htf.length < (DT.home s).length :=
      lt_of_le_of_ne hs_pre.length_le fun heq ↦ hs_eq (List.IsPrefix.eq_of_length hs_pre heq).symm
    rw [dite_eq_left_of_eq_true (eq_true hlen)] at hc
    set b_s := (DT.home s)[htf.length]'hlen
    have hhtf_all : htf ∈ DT.allPieces := DT.home_mem_allPieces f
    have hcb_all : htf ++ [b_s] ∈ DT.allPieces :=
      DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl b_s
    have hf_notU : f ∉ DT.interior (htf ++ [b_s]) := fun hf_in ↦ by
      have h1 := DT.prefix_home_of_mem_interior hcb_all hf_in
      have := h1.length_le; simp [htf] at this
    have hint_to_ft : ∀ {x : V}, x ≠ f → IntDisjReach G (DT.interior (htf ++ [b_s]) : Set V) s x →
        FTReachable G s x f := by
      intro x hxne hr
      obtain ⟨w, hwU, hsw, hwx⟩ := intDisjReach_iff.mp hr
      rw [ftReachable_iff]
      have hsw' : ReachableIn G ({f}ᶜ : Set V) s w := by
        refine hsw.mono_set ?_
        intro z hz heq
        exact hf_notU (Set.mem_singleton_iff.mp heq ▸ hz)
      have hwne : w ≠ f := fun heq ↦ hf_notU (heq ▸ hwU)
      exact hsw'.trans (reachableIn_single hwne hxne hwx)
    rcases hc with h1 | h2
    · rw [h1] at hsome
      cases hfd : firstIntDisj G (DT.interior (htf ++ [b_s]) : Set V) s P with
      | none => rw [hfd] at hsome; cases hsome
      | some i =>
        rw [hfd] at hsome
        dsimp only at hsome
        split_ifs at hsome with hlt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
        obtain ⟨hi_lt, hri, _⟩ := firstIntDisj_eq_some_iff.mp hfd
        have hne : i ≠ fi := by omega
        have hxne : P.verts[i]'hi_lt ≠ f := fun heq ↦
          hne ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))
        exact ⟨hi_lt, hne, rfl, hint_to_ft hxne hri⟩
    · rw [h2] at hsome
      cases hfa : firstIntDisjAfter G (DT.interior (htf ++ [b_s]) : Set V) s P fi with
      | none => rw [hfa] at hsome; cases hsome
      | some i =>
        rw [hfa] at hsome
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        obtain ⟨hi_lt, hgt, hri, _⟩ := firstIntDisjAfter_eq_some_iff.mp hfa
        have hne : i ≠ fi := by omega
        have hxne : P.verts[i]'hi_lt ≠ f := fun heq ↦
          hne ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))
        exact ⟨hi_lt, hne, rfl, hint_to_ft hxne hri⟩

/-- Soundness of every exit candidate `e` from `fInQExitCands`: `e ≠ fi`, `e < P.verts.length`,
and `P[e]` reaches `t` in `G \ {f}`. -/
private lemma fInQExitCands_sound [Finite V] (DT : DecompTree Tri T Finset.univ)
    {t f : V} (hnl : DT.isLeaf (DT.home f) = false) (ht_pre : DT.home f <+: DT.home t)
    (htf_ne : t ≠ f) :
    let htf := DT.home f
    let j := (DT.homeSepPos false f).1
    let fi := (DT.homeSepPos false f).2
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
    let P := ((DT.sepPaths htf)[j]'hj).path
    ∀ c, (c = (fInQExitCands DT t f).1 ∨ c = (fInQExitCands DT t f).2) →
      ∀ e, c = some e →
        ∃ he : e < P.verts.length, e ≠ fi ∧ FTReachable G (P.verts[e]'he) t f := by
  dsimp only
  let htf := DT.home f; let j := (DT.homeSepPos false f).1; let fi := (DT.homeSepPos false f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  obtain ⟨hfi_lt, hfi_eq⟩ := homeSepPos_false_spec DT f
  let P := ((DT.sepPaths htf)[j]'hj).path
  have hfi_rev : (DT.homeSepPos true f).2 = P.verts.length - 1 - fi :=
    (DT.homeSepPos_rev_eq f).2
  intro c hc e hsome
  dsimp only [fInQExitCands] at hc
  by_cases ht_eq : DT.home t = htf
  · simp only [show DT.home t = DT.home f from ht_eq, ↓reduceIte] at hc
    split_ifs at hc with hjt
    · rcases hc with h1 | h2
      · rw [h1] at hsome
        obtain rfl := Option.some.inj hsome
        have hjt_lt : (DT.homeSepPos false t).1 < (DT.sepPaths (DT.home t)).length :=
          (DT.homeSepPos_spec false t).choose
        let Pt := ((DT.sepPaths (DT.home t))[(DT.homeSepPos false t).1]'hjt_lt).path
        have hti_lt' : (DT.homeSepPos false t).2 < Pt.verts.length := by
          simpa [Pt, dirPath_verts_false] using (DT.homeSepPos_spec false t).choose_spec.choose
        have hti_eq' : Pt.verts[(DT.homeSepPos false t).2]'hti_lt' = t := by
          simpa [Pt, dirPath_verts_false] using (DT.homeSepPos_spec false t).choose_spec.choose_spec
        have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a₁ a₂ : ℕ) (_ : a₁ = a₂)
            (ha₁ : a₁ < (DT.sepPaths p₁).length) (ha₂ : a₂ < (DT.sepPaths p₂).length),
            ((DT.sepPaths p₁)[a₁]'ha₁).path.verts = ((DT.sepPaths p₂)[a₂]'ha₂).path.verts := by
          rintro p _ rfl a _ rfl _ _; rfl
        have hverts_eq : Pt.verts = P.verts :=
          hcast (DT.home t) htf ht_eq (DT.homeSepPos false t).1 j hjt hjt_lt hj
        have hti_lt : (DT.homeSepPos false t).2 < P.verts.length := hverts_eq ▸ hti_lt'
        have hti_eq : P.verts[(DT.homeSepPos false t).2]'hti_lt = t := by
          have hget : ∀ (l₁ l₂ : List V) (_ : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
              (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by rintro l _ rfl _ _ _; rfl
          exact (hget _ _ hverts_eq _ hti_lt' hti_lt).symm.trans hti_eq'
        refine ⟨hti_lt, ?_, ?_⟩
        · intro heq; apply htf_ne; rw [← hti_eq, ← hfi_eq]; congr 1
        · rw [hti_eq]; exact ftReachable_iff.mpr (reachableIn_refl htf_ne)
      · rw [h2] at hsome; cases hsome
    · rcases hc with h1 | h2
      · rw [h1] at hsome; cases hsome
      · rw [h2] at hsome; cases hsome
  · simp only [show DT.home t ≠ DT.home f from ht_eq, ↓reduceIte] at hc
    have hlen : htf.length < (DT.home t).length :=
      lt_of_le_of_ne ht_pre.length_le fun heq ↦ ht_eq (List.IsPrefix.eq_of_length ht_pre heq).symm
    rw [dite_eq_left_of_eq_true (eq_true hlen)] at hc
    set b_t := (DT.home t)[htf.length]'hlen
    have hhtf_all : htf ∈ DT.allPieces := DT.home_mem_allPieces f
    have hcb_all : htf ++ [b_t] ∈ DT.allPieces :=
      DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl b_t
    have hf_notU : f ∉ DT.interior (htf ++ [b_t]) := fun hf_in ↦ by
      have h1 := DT.prefix_home_of_mem_interior hcb_all hf_in
      have := h1.length_le; simp [htf] at this
    have hrev_to_ft : ∀ {x : V}, x ≠ f →
        IntDisjReach (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V) t x →
        FTReachable G x t f := by
      intro x hxne hr
      obtain ⟨w, hwU, htw, hwx⟩ := intDisjReach_iff.mp hr
      rw [ftReachable_iff]
      have hwt : ReachableIn G (DT.interior (htf ++ [b_t]) : Set V) w t :=
        reachableIn_revDigraph_iff.mp (by simpa [dirDigraph_true] using htw)
      have hwt' : ReachableIn G ({f}ᶜ : Set V) w t := by
        refine hwt.mono_set ?_
        intro z hz heq
        exact hf_notU (Set.mem_singleton_iff.mp heq ▸ hz)
      have hxw : G.Adj x w := (revDigraph_adj G w x).mp (by simpa [dirDigraph_true] using hwx)
      have hwne : w ≠ f := fun heq ↦ hf_notU (heq ▸ hwU)
      exact (reachableIn_single hxne hwne hxw).trans hwt'
    rcases hc with h1 | h2
    · rw [h1] at hsome
      cases hfa : firstIntDisjAfter (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V) t
          (dirPath P true) (DT.homeSepPos true f).2 with
      | none => rw [hfa] at hsome; cases hsome
      | some r =>
        rw [hfa] at hsome
        simp only [Option.map_some, Option.some.injEq] at hsome
        subst hsome
        obtain ⟨hr_lt', hgt, hrr, _⟩ := firstIntDisjAfter_eq_some_iff.mp hfa
        have hr_lt : r < P.verts.length := by
          simpa [dirPath_verts_true, List.length_reverse] using hr_lt'
        have he_lt : P.verts.length - 1 - r < P.verts.length := by omega
        have he_ne : P.verts.length - 1 - r ≠ fi := by omega
        have hxne : P.verts[P.verts.length - 1 - r]'he_lt ≠ f := fun heq ↦
          he_ne ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))
        have hrr' : IntDisjReach (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V) t
            (P.verts[P.verts.length - 1 - r]'he_lt) := by
          simpa [dirPath_verts_true, List.getElem_reverse] using hrr
        exact ⟨he_lt, he_ne, hrev_to_ft hxne hrr'⟩
    · rw [h2] at hsome
      cases hfd : firstIntDisj (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V) t
          (dirPath P true) with
      | none => rw [hfd] at hsome; cases hsome
      | some r =>
        rw [hfd] at hsome
        dsimp only at hsome
        split_ifs at hsome with hlt
        obtain rfl := Option.some.inj hsome
        obtain ⟨hr_lt', hrr, _⟩ := firstIntDisj_eq_some_iff.mp hfd
        have hr_lt : r < P.verts.length := by
          simpa [dirPath_verts_true, List.length_reverse] using hr_lt'
        have he_lt : P.verts.length - 1 - r < P.verts.length := by omega
        have he_ne : P.verts.length - 1 - r ≠ fi := by omega
        have hxne : P.verts[P.verts.length - 1 - r]'he_lt ≠ f := fun heq ↦
          he_ne ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))
        have hrr' : IntDisjReach (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V) t
            (P.verts[P.verts.length - 1 - r]'he_lt) := by
          simpa [dirPath_verts_true, List.getElem_reverse] using hrr
        exact ⟨he_lt, he_ne, hrev_to_ft hxne hrr'⟩

/-- **Exact Section 3.2 characterization (`main.tex` lines 296--360)**:
when `htf = DT.home f` is internal, `htf <+: DT.home s`, `htf <+: DT.home t`, and `s, t, f` are
distinct (`s ≠ f`, `t ≠ f`, `s ≠ t`), `FTReachable G s t f` holds iff at least one of:
1. a boundary subpath `P_b ∈ DT.bdrySubPaths htf` is crossed (`OptLe firstReach lastReach`),
2. a separator path `P' = (DT.sepPaths htf)[j']` (`j' ≠ j`) is crossed,
3. `s` reaches `t` strictly inside a single child interior `DT.interior (htf ++ [b])`,
4. one of the `≤ 4` pairs `(b_cand, e_cand)` from `(fInQEntryCands, fInQExitCands)` passes
   `checkSecPair` along `P = (DT.sepPaths htf)[j]`. -/
theorem ftReachable_iff_fInQ [Finite V] (DT : DecompTree Tri T Finset.univ)
    {s t f : V} (hnl : DT.isLeaf (DT.home f) = false)
    (hs_pre : DT.home f <+: DT.home s) (ht_pre : DT.home f <+: DT.home t)
    (hsf : s ≠ f) (htf_ne : t ≠ f) :
    let htf := DT.home f
    let j := (DT.homeSepPos false f).1
    let fi := (DT.homeSepPos false f).2
    let lfSec := DT.secLabelOf htf j fi
    let (b1, b2) := fInQEntryCands DT s f
    let (e1, e2) := fInQExitCands DT t f
    FTReachable G s t f ↔
      (∃ k, ∃ hk : k < (DT.bdrySubPaths htf).length,
        OptLe (((DT.bdrySubPaths htf)[k]'hk).path.firstReach ({f}ᶜ : Set V) s)
              (((DT.bdrySubPaths htf)[k]'hk).path.lastReach ({f}ᶜ : Set V) t)) ∨
      (∃ j', ∃ hj' : j' < (DT.sepPaths htf).length, j' ≠ j ∧
        OptLe (((DT.sepPaths htf)[j']'hj').path.firstReach ({f}ᶜ : Set V) s)
              (((DT.sepPaths htf)[j']'hj').path.lastReach ({f}ᶜ : Set V) t)) ∨
      (∃ b : Bool, ReachableIn G (DT.interior (htf ++ [b]) : Set V) s t) ∨
      checkSecPair fi lfSec b1 e1 = true ∨ checkSecPair fi lfSec b1 e2 = true ∨
      checkSecPair fi lfSec b2 e1 = true ∨ checkSecPair fi lfSec b2 e2 = true := by
  classical
  dsimp only
  let htf := DT.home f; let j := (DT.homeSepPos false f).1; let fi := (DT.homeSepPos false f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec false f).choose
  obtain ⟨hfi_lt, hfi_eq⟩ := homeSepPos_false_spec DT f
  let P := ((DT.sepPaths htf)[j]'hj).path
  have hhtf_all : htf ∈ DT.allPieces := DT.home_mem_allPieces f
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hhtf_all).mpr hnl)
  have hf_int : f ∈ DT.interior htf := DT.sepVerts_subset_interior htf (DT.mem_sepVerts_home f)
  have hf_not_bdry : f ∉ DT.bdry htf := (DT.mem_interior_iff_notMem_bdry.mp hf_int).2
  have hs_int : s ∈ DT.interior htf := DT.mem_interior_of_prefix_home hs_pre
  have ht_int : t ∈ DT.interior htf := DT.mem_interior_of_prefix_home ht_pre
  constructor
  · -- COMPLETENESS (`FTReachable G s t f → RHS`)
    intro hft
    obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp (ftReachable_iff.mp hft)
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    have hhead : l.head hne = s := by
      have := List.head?_eq_some_head hne; rw [hh] at this; exact Option.some.inj this.symm
    have hlast : l.getLast hne = t := by
      have := List.getLast?_eq_some_getLast hne; rw [hl] at this; exact Option.some.inj this.symm
    have hsplit_at : ∀ (m : ℕ) (hm : m < l.length),
        FTReachable G s (l[m]'hm) f ∧ FTReachable G (l[m]'hm) t f := by
      intro m hm
      constructor
      · rw [ftReachable_iff, reachableIn_iff_exists_list]
        have hlen_t : (l.take (m + 1)).length = m + 1 := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        refine ⟨l.take (m + 1), ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_take hx)⟩
        · rw [List.isChain_iff_getElem] at hch ⊢
          intro r hr; rw [hlen_t] at hr; simp only [List.getElem_take]; exact hch r (by omega)
        · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
        · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega : m < (l.take (m + 1)).length), List.getElem_take]
      · rw [ftReachable_iff, reachableIn_iff_exists_list]
        refine ⟨l.drop m, ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_drop hx)⟩
        · rw [List.isChain_iff_getElem] at hch ⊢
          intro r hr; simp only [List.length_drop] at hr; simp only [List.getElem_drop]
          simpa [Nat.add_assoc] using hch (m + r) (by omega)
        · rw [List.head?_drop, List.getElem?_eq_getElem hm]
        · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
    have hopt_of_mem : ∀ (Q : DirectedPath G) (m : ℕ) (hm : m < l.length),
        l[m]'hm ∈ Q.verts →
          OptLe (Q.firstReach ({f}ᶜ : Set V) s) (Q.lastReach ({f}ᶜ : Set V) t) := by
      intro Q m hm hmemQ
      obtain ⟨hsm, hmt⟩ := hsplit_at m hm
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemQ
      cases hf1 : Q.firstReach ({f}ᶜ : Set V) s with
      | none =>
        exact ((DirectedPath.firstReach_eq_none_iff.mp hf1) idx hidx
          (hget ▸ ftReachable_iff.mp hsm)).elim
      | some i1 =>
        cases hf2 : Q.lastReach ({f}ᶜ : Set V) t with
        | none =>
          exact ((DirectedPath.lastReach_eq_none_iff.mp hf2) idx hidx
            (hget ▸ ftReachable_iff.mp hmt)).elim
        | some i2 =>
          have h1 := (DirectedPath.firstReach_eq_some_iff.mp hf1).2.2 idx hidx
            (hget ▸ ftReachable_iff.mp hsm)
          have h2 := (DirectedPath.lastReach_eq_some_iff.mp hf2).2.2 idx hidx
            (hget ▸ ftReachable_iff.mp hmt)
          exact OptLe_iff.mpr ⟨i1, i2, rfl, rfl, le_trans h1 h2⟩
    -- Case 1: Does `l` ever leave `DT.interior htf`?
    by_cases hexit_htf : ∃ m, ∃ hm : m < l.length, l[m]'hm ∉ DT.interior htf
    · left
      obtain ⟨m, hm, _, hm_bdry, _⟩ :=
        DT.walk_first_exit_mem_bdry hhtf_all hch hne (hhead.symm ▸ hs_int) hexit_htf
      obtain ⟨eb, heb, hmem_eb⟩ := (DT.mem_bdry_iff_exists_bdrySubPaths hhtf_all _).mp hm_bdry
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem heb
      exact ⟨k, hk, hopt_of_mem _ m hm hmem_eb⟩
    · push Not at hexit_htf
      have hl_int : ∀ v ∈ l, v ∈ DT.interior htf := fun v hv ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv; exact hexit_htf m hm
      -- Case 2: Does `l` visit any other separator path `P' = (DT.sepPaths htf)[j']` (`j' ≠ j`)?
      by_cases hother : ∃ m, ∃ hm : m < l.length,
          ∃ j', ∃ hj' : j' < (DT.sepPaths htf).length, j' ≠ j ∧
            l[m]'hm ∈ ((DT.sepPaths htf)[j']'hj').path.verts
      · right; left
        obtain ⟨m, hm, j', hj', hne_j, hmem_j'⟩ := hother
        exact ⟨j', hj', hne_j, hopt_of_mem _ m hm hmem_j'⟩
      · push Not at hother
        -- Every vertex of `l` is now in `DT.incisionSet htf j hj`!
        have hl_inc : ∀ v ∈ l, v ∈ DT.incisionSet htf j hj := by
          intro v hv
          by_cases hv_sep : v ∈ DT.sepVerts htf
          · obtain ⟨esep, hesep, hv_esep⟩ :=
              (DT.mem_sepVerts_iff_exists_sepPaths hhtf_all v).mp hv_sep
            obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hesep
            by_cases hj'j : j' = j
            · subst hj'j; exact Or.inr hv_esep
            · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
              exact (hother m hm j' hj' hj'j hv_esep).elim
          · exact Or.inl ⟨hl_int v hv, hv_sep⟩
        -- Case 3: Does `l` avoid `P` altogether?
        by_cases hhitP : ∃ m, ∃ hm : m < l.length, l[m]'hm ∈ P.verts
        · -- Case 4: `l` hits `P`! Take first hit `k1` and last hit `k2` on `P`!
          right; right; right
          let k1 := Nat.find hhitP
          obtain ⟨hk1, hk1_P⟩ := Nat.find_spec hhitP
          have hk1_before : ∀ r, ∀ hr : r < k1, l[r]'(lt_trans hr hk1) ∉ P.verts :=
            fun r hr hmem ↦ Nat.find_min hhitP hr ⟨lt_trans hr hk1, hmem⟩
          let hitSet : Finset ℕ := (Finset.range l.length).filter fun m ↦
            ∃ hm : m < l.length, l[m]'hm ∈ P.verts
          have hhit_ne : hitSet.Nonempty :=
            ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hk1, hk1_P⟩⟩
          let k2 := hitSet.max' hhit_ne
          have hk2_mem := Finset.mem_filter.mp (Finset.max'_mem hitSet hhit_ne)
          obtain ⟨hk2, hk2_P⟩ := hk2_mem.2
          have hk1_le_k2 : k1 ≤ k2 := Finset.le_max' hitSet k1
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hk1, hk1_P⟩)
          have hk2_after : ∀ r, ∀ hr : r < l.length, k2 < r → l[r]'hr ∉ P.verts := by
            intro r hr hgt hmem
            have hle := Finset.le_max' hitSet r
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr, hmem⟩)
            omega
          obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hk1_P
          obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hk2_P
          have hi1_ne : i1 ≠ fi := fun heq ↦
            hS _ (List.getElem_mem hk1) (Set.mem_singleton_iff.mpr (hget1.symm.trans (by
              rw [← hfi_eq]; congr 1)))
          have hi2_ne : i2 ≠ fi := fun heq ↦
            hS _ (List.getElem_mem hk2) (Set.mem_singleton_iff.mpr (hget2.symm.trans (by
              rw [← hfi_eq]; congr 1)))
          -- Middle walk `P[i1] ⇝ P[i2]` inside `DT.incisionDigraph htf j hj` avoiding `f`!
          have hmid_ft : FTReachable (DT.incisionDigraph htf j hj) (P.verts[i1]'hi1)
              (P.verts[i2]'hi2) f := by
            rw [ftReachable_incision_iff DT hj (Or.inr (List.getElem_mem hi1))
              (Or.inr (List.getElem_mem hi2)), reachableIn_iff_exists_list]
            let mid := (l.take (k2 + 1)).drop k1
            have hlen_t : (l.take (k2 + 1)).length = k2 + 1 := by
              rw [List.length_take, Nat.min_eq_left (by omega)]
            have hlen_m : mid.length = k2 + 1 - k1 := by simp [mid, hlen_t]
            refine ⟨mid, ?_, ?_, ?_, fun v hv ↦
              ⟨hl_inc v (List.mem_of_mem_take (List.mem_of_mem_drop hv)),
               hS v (List.mem_of_mem_take (List.mem_of_mem_drop hv))⟩⟩
            · rw [List.isChain_iff_getElem] at hch ⊢
              intro r hr
              simp only [mid, List.length_drop, hlen_t] at hr
              simp only [mid, List.getElem_drop, List.getElem_take]
              simpa [Nat.add_assoc] using hch (k1 + r) (by omega)
            · simp only [mid, List.head?_drop, List.getElem?_eq_getElem (by omega : k1 <
                (l.take (k2 + 1)).length), List.getElem_take]
              exact congrArg some hget1.symm
            · have hnot : ¬ (l.take (k2 + 1)).length ≤ k1 := by omega
              rw [List.getLast?_drop, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
                List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
                List.getElem?_eq_getElem (by omega : k2 < (l.take (k2 + 1)).length),
                List.getElem_take, hget2]
          -- Show `b1` or `b2` covers `i1` with `b ≤ i1` on the same side of `fi`!
          have hex_b : ∃ (b : ℕ) (hb : b < P.verts.length), b ≠ fi ∧
              (some (b, DT.secLabelOf htf j b) = (fInQEntryCands DT s f).1 ∨
               some (b, DT.secLabelOf htf j b) = (fInQEntryCands DT s f).2) ∧
              FTReachable (DT.incisionDigraph htf j hj) (P.verts[b]'hb) (P.verts[i1]'hi1) f := by
            by_cases hs_eq : DT.home s = htf
            · -- `s ∈ DT.sepVerts htf`, so `s` MUST be on `P` (`k1 = 0`, `s = P[i1]`)!
              have hs_sep : s ∈ DT.sepVerts htf := hs_eq ▸ DT.mem_sepVerts_home s
              have hs_P : s ∈ P.verts := by
                have := hl_inc s (hhead ▸ List.head_mem hne)
                rcases this with ⟨_, hns⟩ | hP
                · exact (hns hs_sep).elim
                · exact hP
              have hk1_0 : k1 = 0 := by
                by_contra hpos
                exact hk1_before 0 (by omega)
                  (by rwa [← List.head_eq_getElem_zero hne, hhead])
              have hs_eq_i1 : s = P.verts[i1]'hi1 := by
                have h0s : s = l[0]'(by omega) := hhead.symm.trans (List.head_eq_getElem_zero hne)
                have h0k : l[0]'(by omega) = l[k1]'hk1 := by congr 1; exact hk1_0.symm
                exact h0s.trans (h0k.trans hget1.symm)
              -- Identify `(DT.homeSepPos false s).1 = j` and `.2 = i1`!
              have hjs_lt : (DT.homeSepPos false s).1 < (DT.sepPaths (DT.home s)).length :=
                (DT.homeSepPos_spec false s).choose
              let Ps := ((DT.sepPaths (DT.home s))[(DT.homeSepPos false s).1]'hjs_lt).path
              have hsi_lt' : (DT.homeSepPos false s).2 < Ps.verts.length := by
                simpa [Ps, dirPath_verts_false] using
                  (DT.homeSepPos_spec false s).choose_spec.choose
              have hsi_eq' : Ps.verts[(DT.homeSepPos false s).2]'hsi_lt' = s := by
                simpa [Ps, dirPath_verts_false] using
                  (DT.homeSepPos_spec false s).choose_spec.choose_spec
              have hjs_mem : s ∈ ((DT.sepPaths htf)[(DT.homeSepPos false s).1]'
                  (hs_eq ▸ hjs_lt)).path.verts := by
                have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a : ℕ)
                    (ha₁ : a < (DT.sepPaths p₁).length) (ha₂ : a < (DT.sepPaths p₂).length),
                    s ∈ ((DT.sepPaths p₁)[a]'ha₁).path.verts →
                    s ∈ ((DT.sepPaths p₂)[a]'ha₂).path.verts := by rintro p _ rfl _ _ _ h; exact h
                have hmem_s : s ∈ Ps.verts := hsi_eq' ▸ List.getElem_mem hsi_lt'
                exact hcast _ _ hs_eq _ hjs_lt _ hmem_s
              have hjs_eq : (DT.homeSepPos false s).1 = j := by
                by_contra hne_j
                exact DT.sepPaths_pairwise_disjoint hhtf_all (hs_eq ▸ hjs_lt) hj hne_j hjs_mem hs_P
              have hsi_eq_i1 : (DT.homeSepPos false s).2 = i1 := by
                have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a₁ a₂ : ℕ) (_ : a₁ = a₂)
                    (ha₁ : a₁ < (DT.sepPaths p₁).length) (ha₂ : a₂ < (DT.sepPaths p₂).length),
                    ((DT.sepPaths p₁)[a₁]'ha₁).path.verts = ((DT.sepPaths p₂)[a₂]'ha₂).path.verts :=
                  by rintro p _ rfl a _ rfl _ _; rfl
                have hveq : Ps.verts = P.verts := hcast _ _ hs_eq _ _ hjs_eq hjs_lt hj
                have hsi_lt : (DT.homeSepPos false s).2 < P.verts.length := hveq ▸ hsi_lt'
                have hget : ∀ (l₁ l₂ : List V) (_ : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
                    (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by rintro l _ rfl _ _ _; rfl
                have hsi_eq_s : P.verts[(DT.homeSepPos false s).2]'hsi_lt = s :=
                  (hget _ _ hveq _ hsi_lt' hsi_lt).symm.trans hsi_eq'
                exact (List.Nodup.getElem_inj_iff P.nodup).mp (hsi_eq_s.trans hs_eq_i1)
              refine ⟨i1, hi1, hi1_ne, Or.inl ?_,
                ftReachable_iff.mpr (reachableIn_refl (fun heq ↦ hi1_ne
                  ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))))⟩
              dsimp only [fInQEntryCands]
              simp only [show DT.home s = DT.home f from hs_eq,
                show (DT.homeSepPos false s).1 = (DT.homeSepPos false f).1 from hjs_eq,
                hsi_eq_i1, ↓reduceIte]
              rfl
            · -- `DT.home s ≠ htf`: `s ∈ DT.interior (htf ++ [b_s])`, so `k1 > 0` and prefix ⊆ `U`!
              have hlen : htf.length < (DT.home s).length :=
                lt_of_le_of_ne hs_pre.length_le fun heq ↦
                  hs_eq (List.IsPrefix.eq_of_length hs_pre heq).symm
              set b_s := (DT.home s)[htf.length]'hlen
              have hs_child_pre : htf ++ [b_s] <+: DT.home s := by
                obtain ⟨tail, htail⟩ := hs_pre
                cases tail with
                | nil =>
                  simp only [List.append_nil] at htail
                  exact (hs_eq htail.symm).elim
                | cons c cs =>
                  have hc : c = b_s := by
                    dsimp only [b_s, htf]
                    simp [← htail]
                  exact ⟨cs, by simpa [hc] using htail⟩
              have hs_U : s ∈ DT.interior (htf ++ [b_s]) :=
                DT.mem_interior_of_prefix_home hs_child_pre
              have hs_notP : s ∉ P.verts := fun hmem ↦
                hs_eq (DT.eq_home_of_mem_sepVerts hhtf_all
                  (((DT.sepPaths htf)[j]'hj).subset_sepVerts s hmem)).symm
              have hk1_pos : 0 < k1 := by
                by_contra h0; have hk10 : k1 = 0 := by omega
                have h0s := List.head_eq_getElem_zero hne; rw [hhead] at h0s
                have h0k : l[0]'(by omega) = l[k1]'hk1 := by congr 1; exact hk10.symm
                exact hs_notP (by rw [h0s, h0k]; exact hk1_P)
              -- Prefix `l.take k1` avoids `DT.sepVerts htf`, hence stays in `DT.interior (htf ++
              -- [b_s])`!
              let pref := l.take k1
              have hpref_len : pref.length = k1 := by
                rw [List.length_take, Nat.min_eq_left (by omega)]
              have hpref_ne : pref ≠ [] := by
                intro h0; rw [h0] at hpref_len; simp at hpref_len; omega
              have hpref_ch : pref.IsChain G.Adj := by
                rw [List.isChain_iff_getElem] at hch ⊢
                intro r hr; rw [hpref_len] at hr; simp only [pref, List.getElem_take]
                exact hch r (by omega)
              have hpref_head : pref.head hpref_ne = s := by
                have := List.head?_eq_some_head hpref_ne
                rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh] at this
                exact Option.some.inj this.symm
              have hpref_U : ∀ v ∈ pref, v ∈ DT.interior (htf ++ [b_s]) := by
                refine DT.walk_stays_in_child_interior_of_head hhtf_all hnl b_s hpref_ch hpref_ne
                  (hpref_head.symm ▸ hs_U) fun v hv ↦ ?_
                obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
                rw [hpref_len] at hr; simp only [pref, List.getElem_take]
                have hr_l : r < l.length := by omega
                refine ⟨hl_int (l[r]'hr_l) (List.getElem_mem hr_l), fun hsep ↦ ?_⟩
                rcases hl_inc (l[r]'hr_l) (List.getElem_mem hr_l) with ⟨_, hns⟩ | hP
                · exact hns hsep
                · exact hk1_before r hr hP
              have hid_i1 : IntDisjReach G (DT.interior (htf ++ [b_s]) : Set V) s
                  (P.verts[i1]'hi1) := by
                rw [intDisjReach_iff]
                refine ⟨l[k1 - 1]'(by omega),
                  hpref_U _ (by
                    have hmem : pref[k1 - 1]'(by omega) ∈ pref := List.getElem_mem _
                    simpa [pref, List.getElem_take] using hmem), ?_, ?_⟩
                · rw [reachableIn_iff_exists_list]
                  refine ⟨pref, hpref_ch, ?_, ?_, hpref_U⟩
                  · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
                  · rw [List.getLast?_eq_getElem?, hpref_len,
                      List.getElem?_eq_getElem (by omega : k1 - 1 < pref.length),
                      List.getElem_take]
                · have := List.isChain_iff_getElem.mp hch (k1 - 1) (by omega)
                  simpa [Nat.sub_add_cancel hk1_pos, hget1] using this
              rcases lt_or_gt_of_ne hi1_ne with hlt | hgt
              · -- `i1 < fi`: `firstIntDisj` returns `some b` with `b ≤ i1 < fi`!
                cases hfd : firstIntDisj G (DT.interior (htf ++ [b_s]) : Set V) s P with
                | none => exact (firstIntDisj_eq_none_iff.mp hfd i1 hi1 hid_i1).elim
                | some b =>
                  obtain ⟨hb_lt, _, hb_min⟩ := firstIntDisj_eq_some_iff.mp hfd
                  have hble : b ≤ i1 := hb_min i1 hi1 hid_i1
                  have hbltf : b < fi := lt_of_le_of_lt hble hlt
                  refine ⟨b, hb_lt, by omega, Or.inl ?_, ?_⟩
                  · dsimp only [fInQEntryCands]
                    simp only [show DT.home s ≠ DT.home f from hs_eq, ↓reduceIte]
                    rw [dite_eq_left_of_eq_true (eq_true hlen)]
                    dsimp only
                    rw [hfd]
                    simp only [show b < (DT.homeSepPos false f).2 from hbltf, ↓reduceIte]
                    rfl
                  · rw [ftReachable_iff]
                    refine (DT.incisionPath htf j hj).reachableIn_of_le hble hi1
                      fun m hm _ hmi heq ↦ ?_
                    have hmeq : m = fi :=
                      (List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm)
                    omega
              · -- `fi < i1`: `firstIntDisjAfter` returns `some b` with `fi < b ≤ i1`!
                cases hfa : firstIntDisjAfter G (DT.interior (htf ++ [b_s]) : Set V) s P fi with
                | none => exact ((firstIntDisjAfter_eq_none_iff.mp hfa) i1 hi1 hgt hid_i1).elim
                | some b =>
                  obtain ⟨hb_lt, hfb, _, hb_min⟩ := firstIntDisjAfter_eq_some_iff.mp hfa
                  have hble : b ≤ i1 := hb_min i1 hi1 hgt hid_i1
                  refine ⟨b, hb_lt, by omega, Or.inr ?_, ?_⟩
                  · dsimp only [fInQEntryCands]
                    simp only [show DT.home s ≠ DT.home f from hs_eq, ↓reduceIte]
                    rw [dite_eq_left_of_eq_true (eq_true hlen)]
                    dsimp only
                    rw [hfa]; rfl
                  · rw [ftReachable_iff]
                    refine (DT.incisionPath htf j hj).reachableIn_of_le hble hi1
                      fun m hm hbm _ heq ↦ ?_
                    have hmeq : m = fi :=
                      (List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm)
                    omega
          -- Symmetrically, show `e1` or `e2` covers `i2` with `i2 ≤ e` on the same side of `fi`!
          have hex_e : ∃ (e : ℕ) (he : e < P.verts.length), e ≠ fi ∧
              (some e = (fInQExitCands DT t f).1 ∨ some e = (fInQExitCands DT t f).2) ∧
              FTReachable (DT.incisionDigraph htf j hj) (P.verts[i2]'hi2) (P.verts[e]'he) f := by
            by_cases ht_eq : DT.home t = htf
            · have ht_sep : t ∈ DT.sepVerts htf := ht_eq ▸ DT.mem_sepVerts_home t
              have ht_P : t ∈ P.verts := by
                have := hl_inc t (hlast ▸ List.getLast_mem hne)
                rcases this with ⟨_, hns⟩ | hP
                · exact (hns ht_sep).elim
                · exact hP
              have hk2_last : k2 = l.length - 1 := by
                by_contra hne_l
                have hgt : k2 < l.length - 1 := by omega
                exact hk2_after (l.length - 1) (by omega) hgt
                  (by rw [← List.getLast_eq_getElem hne, hlast]; exact ht_P)
              have ht_eq_i2 : t = P.verts[i2]'hi2 := by
                have hgl : t = l[l.length - 1]'(by omega) :=
                  hlast.symm.trans (List.getLast_eq_getElem hne)
                have hlk : l[l.length - 1]'(by omega) = l[k2]'hk2 := by congr 1; exact hk2_last.symm
                exact hgl.trans (hlk.trans hget2.symm)
              have hjt_lt : (DT.homeSepPos false t).1 < (DT.sepPaths (DT.home t)).length :=
                (DT.homeSepPos_spec false t).choose
              let Pt := ((DT.sepPaths (DT.home t))[(DT.homeSepPos false t).1]'hjt_lt).path
              have hti_lt' : (DT.homeSepPos false t).2 < Pt.verts.length := by
                simpa [Pt, dirPath_verts_false] using
                  (DT.homeSepPos_spec false t).choose_spec.choose
              have hti_eq' : Pt.verts[(DT.homeSepPos false t).2]'hti_lt' = t := by
                simpa [Pt, dirPath_verts_false] using
                  (DT.homeSepPos_spec false t).choose_spec.choose_spec
              have hjt_mem : t ∈ ((DT.sepPaths htf)[(DT.homeSepPos false t).1]'
                  (ht_eq ▸ hjt_lt)).path.verts := by
                have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a : ℕ)
                    (ha₁ : a < (DT.sepPaths p₁).length) (ha₂ : a < (DT.sepPaths p₂).length),
                    t ∈ ((DT.sepPaths p₁)[a]'ha₁).path.verts →
                    t ∈ ((DT.sepPaths p₂)[a]'ha₂).path.verts := by rintro p _ rfl _ _ _ h; exact h
                have hmem_t : t ∈ Pt.verts := hti_eq' ▸ List.getElem_mem hti_lt'
                exact hcast _ _ ht_eq _ hjt_lt _ hmem_t
              have hjt_eq : (DT.homeSepPos false t).1 = j := by
                by_contra hne_j
                exact DT.sepPaths_pairwise_disjoint hhtf_all (ht_eq ▸ hjt_lt) hj hne_j hjt_mem ht_P
              have hti_eq_i2 : (DT.homeSepPos false t).2 = i2 := by
                have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (a₁ a₂ : ℕ) (_ : a₁ = a₂)
                    (ha₁ : a₁ < (DT.sepPaths p₁).length) (ha₂ : a₂ < (DT.sepPaths p₂).length),
                    ((DT.sepPaths p₁)[a₁]'ha₁).path.verts = ((DT.sepPaths p₂)[a₂]'ha₂).path.verts :=
                  by rintro p _ rfl a _ rfl _ _; rfl
                have hveq : Pt.verts = P.verts := hcast _ _ ht_eq _ _ hjt_eq hjt_lt hj
                have hti_lt : (DT.homeSepPos false t).2 < P.verts.length := hveq ▸ hti_lt'
                have hget : ∀ (l₁ l₂ : List V) (_ : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length)
                    (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by rintro l _ rfl _ _ _; rfl
                have hti_eq_t : P.verts[(DT.homeSepPos false t).2]'hti_lt = t :=
                  (hget _ _ hveq _ hti_lt' hti_lt).symm.trans hti_eq'
                exact (List.Nodup.getElem_inj_iff P.nodup).mp (hti_eq_t.trans ht_eq_i2)
              refine ⟨i2, hi2, hi2_ne, Or.inl ?_,
                ftReachable_iff.mpr (reachableIn_refl (fun heq ↦ hi2_ne
                  ((List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm))))⟩
              dsimp only [fInQExitCands]
              simp only [show DT.home t = DT.home f from ht_eq,
                show (DT.homeSepPos false t).1 = (DT.homeSepPos false f).1 from hjt_eq,
                hti_eq_i2, ↓reduceIte]
            · have hlen : htf.length < (DT.home t).length :=
                lt_of_le_of_ne ht_pre.length_le fun heq ↦
                  ht_eq (List.IsPrefix.eq_of_length ht_pre heq).symm
              set b_t := (DT.home t)[htf.length]'hlen
              have ht_child_pre : htf ++ [b_t] <+: DT.home t := by
                obtain ⟨tail, htail⟩ := ht_pre
                cases tail with
                | nil =>
                  simp only [List.append_nil] at htail
                  exact (ht_eq htail.symm).elim
                | cons c cs =>
                  have hc : c = b_t := by
                    dsimp only [b_t, htf]
                    simp [← htail]
                  exact ⟨cs, by simpa [hc] using htail⟩
              have ht_U : t ∈ DT.interior (htf ++ [b_t]) :=
                DT.mem_interior_of_prefix_home ht_child_pre
              have ht_notP : t ∉ P.verts := fun hmem ↦
                ht_eq (DT.eq_home_of_mem_sepVerts hhtf_all
                  (((DT.sepPaths htf)[j]'hj).subset_sepVerts t hmem)).symm
              have hk2_lt_last : k2 + 1 < l.length := by
                by_contra hge; have hk2l : k2 = l.length - 1 := by omega
                have hgl := List.getLast_eq_getElem hne; rw [hlast] at hgl
                have hlk : l[l.length - 1]'(by omega) = l[k2]'hk2 := by congr 1; exact hk2l.symm
                exact ht_notP (by rw [hgl, hlk]; exact hk2_P)
              let suff := l.drop (k2 + 1)
              have hsuff_len : suff.length = l.length - (k2 + 1) := List.length_drop
              have hsuff_ne : suff ≠ [] := by
                intro h0; rw [h0] at hsuff_len; simp at hsuff_len; omega
              have hsuff_ch : suff.IsChain G.Adj := by
                rw [List.isChain_iff_getElem] at hch ⊢
                intro r hr; rw [hsuff_len] at hr; simp only [suff, List.getElem_drop]
                simpa [Nat.add_assoc] using hch (k2 + 1 + r) (by omega)
              have hsuff_last : suff.getLast hsuff_ne = t := by
                have := List.getLast?_eq_some_getLast hsuff_ne
                have hnot : ¬ l.length ≤ k2 + 1 := by omega
                rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hl] at this
                exact Option.some.inj this.symm
              have hsuff_U : ∀ v ∈ suff, v ∈ DT.interior (htf ++ [b_t]) := by
                refine DT.walk_stays_in_child_interior_of_last hhtf_all hnl b_t hsuff_ch hsuff_ne
                  (hsuff_last.symm ▸ ht_U) fun v hv ↦ ?_
                obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
                rw [hsuff_len] at hr; simp only [suff, List.getElem_drop]
                have hrl : k2 + 1 + r < l.length := by omega
                refine ⟨hl_int (l[k2 + 1 + r]'hrl) (List.getElem_mem hrl), fun hsep ↦ ?_⟩
                rcases hl_inc (l[k2 + 1 + r]'hrl) (List.getElem_mem hrl) with ⟨_, hns⟩ | hP
                · exact hns hsep
                · exact hk2_after (k2 + 1 + r) hrl (by omega) hP
              let r2 := P.verts.length - 1 - i2
              have hr2_lt : r2 < (dirPath P true).verts.length := by
                rw [dirPath_verts_true, List.length_reverse]; omega
              have hr2_get : (dirPath P true).verts[r2]'hr2_lt = P.verts[i2]'hi2 := by
                simp only [dirPath_verts_true, List.getElem_reverse]
                congr 1; omega
              have hid_r2 : IntDisjReach (dirDigraph G true) (DT.interior (htf ++ [b_t]) : Set V)
                  t ((dirPath P true).verts[r2]'hr2_lt) := by
                rw [intDisjReach_iff, hr2_get]
                have hw_U : l[k2 + 1]'hk2_lt_last ∈ DT.interior (htf ++ [b_t]) := by
                  have hmem : suff[0]'(by omega) ∈ suff := List.getElem_mem _
                  simpa [suff, List.getElem_drop] using hsuff_U _ hmem
                refine ⟨l[k2 + 1]'hk2_lt_last, hw_U, ?_, ?_⟩
                · rw [dirDigraph_true, reachableIn_revDigraph_iff, reachableIn_iff_exists_list]
                  refine ⟨suff, hsuff_ch, ?_, ?_, hsuff_U⟩
                  · rw [List.head?_drop, List.getElem?_eq_getElem hk2_lt_last]
                  · have hnot : ¬ l.length ≤ k2 + 1 := by omega
                    rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hl]
                · rw [dirDigraph_true, revDigraph_adj]
                  have := List.isChain_iff_getElem.mp hch k2 hk2_lt_last
                  simpa [hget2] using this
              have hfi_rev : (DT.homeSepPos true f).2 = P.verts.length - 1 - fi :=
                (DT.homeSepPos_rev_eq f).2
              rcases lt_or_gt_of_ne hi2_ne with hlt | hgt
              · -- `i2 < fi`, so `fi_rev < r2`: `firstIntDisjAfter` gives `r` (`fi_rev < r ≤ r2`)
                have hgt_rev : (DT.homeSepPos true f).2 < r2 := by
                  dsimp only [r2, P, htf, j, fi] at hfi_rev hi2 hfi_lt ⊢; omega
                cases hfa : firstIntDisjAfter (dirDigraph G true)
                    (DT.interior (htf ++ [b_t]) : Set V) t (dirPath P true)
                    (DT.homeSepPos true f).2 with
                | none =>
                  exact ((firstIntDisjAfter_eq_none_iff.mp hfa) r2 hr2_lt hgt_rev hid_r2).elim
                | some r =>
                  obtain ⟨hr_lt', hfr, _, hr_min⟩ := firstIntDisjAfter_eq_some_iff.mp hfa
                  have hr_lt : r < P.verts.length := by
                    simpa [dirPath_verts_true, List.length_reverse] using hr_lt'
                  have hr_le : r ≤ r2 := hr_min r2 hr2_lt hgt_rev hid_r2
                  set e := P.verts.length - 1 - r
                  have he_lt : e < P.verts.length := by omega
                  have hi2_le_e : i2 ≤ e := by omega
                  have he_lt_fi : e < fi := by omega
                  refine ⟨e, he_lt, by omega, Or.inl ?_, ?_⟩
                  · dsimp only [fInQExitCands]
                    simp only [show DT.home t ≠ DT.home f from ht_eq, ↓reduceIte]
                    rw [dite_eq_left_of_eq_true (eq_true hlen)]
                    dsimp only
                    rw [hfa]; rfl
                  · rw [ftReachable_iff]
                    refine (DT.incisionPath htf j hj).reachableIn_of_le hi2_le_e he_lt
                      fun m hm _ hme heq ↦ ?_
                    have hmeq : m = fi :=
                      (List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm)
                    omega
              · -- `fi < i2`, so `r2 < fi_rev`: `firstIntDisj` returns `r` with `r ≤ r2 < fi_rev`
                have hlt_rev : r2 < (DT.homeSepPos true f).2 := by
                  dsimp only [r2, P] at hfi_rev hi2 hfi_lt ⊢; omega
                cases hfd : firstIntDisj (dirDigraph G true)
                    (DT.interior (htf ++ [b_t]) : Set V) t (dirPath P true) with
                | none => exact (firstIntDisj_eq_none_iff.mp hfd r2 hr2_lt hid_r2).elim
                | some r =>
                  obtain ⟨hr_lt', _, hr_min⟩ := firstIntDisj_eq_some_iff.mp hfd
                  have hr_lt : r < P.verts.length := by
                    simpa [dirPath_verts_true, List.length_reverse] using hr_lt'
                  have hr_le : r ≤ r2 := hr_min r2 hr2_lt hid_r2
                  have hr_lt_rev : r < (DT.homeSepPos true f).2 := lt_of_le_of_lt hr_le hlt_rev
                  set e := P.verts.length - 1 - r
                  have he_lt : e < P.verts.length := by omega
                  have hi2_le_e : i2 ≤ e := by omega
                  have hfi_lt_e : fi < e := by omega
                  refine ⟨e, he_lt, by omega, Or.inr ?_, ?_⟩
                  · dsimp only [fInQExitCands]
                    simp only [show DT.home t ≠ DT.home f from ht_eq, ↓reduceIte]
                    rw [dite_eq_left_of_eq_true (eq_true hlen)]
                    dsimp only
                    rw [hfd]; simp only [hr_lt_rev, ↓reduceIte]; rfl
                  · rw [ftReachable_iff]
                    refine (DT.incisionPath htf j hj).reachableIn_of_le hi2_le_e he_lt
                      fun m hm hmi _ heq ↦ ?_
                    have hmeq : m = fi :=
                      (List.Nodup.getElem_inj_iff P.nodup).mp (heq.trans hfi_eq.symm)
                    omega
          obtain ⟨b, hb, hbf, hbor, hbi1⟩ := hex_b
          obtain ⟨e, he, hef, heor, hi2e⟩ := hex_e
          have hbe_ft : FTReachable (DT.incisionDigraph htf j hj) (P.verts[b]'hb)
              (P.verts[e]'he) (P.verts[fi]'hfi_lt) := by
            rw [hfi_eq]
            exact ftReachable_iff.mpr
              (((ftReachable_iff.mp hbi1).trans (ftReachable_iff.mp hmid_ft)).trans
                (ftReachable_iff.mp hi2e))
          have hchk : checkSecPair fi (DT.secLabelOf htf j fi)
              (some (b, DT.secLabelOf htf j b)) (some e) = true :=
            (checkSecPair_eq_true_iff DT hC hj hb he hfi_lt hbf hef).mpr hbe_ft
          rcases hbor with hb1 | hb2 <;> rcases heor with he1 | he2
          · left; rwa [← hb1, ← he1]
          · right; left; rwa [← hb1, ← he2]
          · right; right; left; rwa [← hb2, ← he1]
          · right; right; right; rwa [← hb2, ← he2]
        · -- Case 3: `l` NEVER visits `P` (nor any other separator path of `htf`, nor `∂htf`)!
          push Not at hhitP
          have hl_avoid : ∀ v ∈ l, v ∈ DT.interior htf ∧ v ∉ DT.sepVerts htf := by
            intro v hv
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
            refine ⟨hl_int _ (List.getElem_mem hm), fun hsep ↦ ?_⟩
            rcases hl_inc _ (List.getElem_mem hm) with ⟨_, hns⟩ | hP
            · exact hns hsep
            · exact hhitP m hm hP
          have hs_avoid : s ∈ DT.interior htf ∧ s ∉ DT.sepVerts htf :=
            hl_avoid s (hhead ▸ List.head_mem hne)
          have hs_child : s ∈ DT.interior (htf ++ [true]) ∨ s ∈ DT.interior (htf ++ [false]) := by
            have hmem : s ∈ DT.interior htf \ DT.sepVerts htf :=
              Finset.mem_sdiff.mpr hs_avoid
            rw [(DT.interior_sdiff_sepVerts_eq_union_children hhtf_all hnl).1] at hmem
            exact Finset.mem_union.mp hmem
          right; right; left
          rcases hs_child with hT | hF
          · refine ⟨true, reachableIn_iff_exists_list.mpr ⟨l, hch, hh, hl,
              DT.walk_stays_in_child_interior_of_head hhtf_all hnl true hch hne
                (hhead.symm ▸ hT) hl_avoid⟩⟩
          · refine ⟨false, reachableIn_iff_exists_list.mpr ⟨l, hch, hh, hl,
              DT.walk_stays_in_child_interior_of_head hhtf_all hnl false hch hne
                (hhead.symm ▸ hF) hl_avoid⟩⟩
  · -- SOUNDNESS (`RHS → FTReachable G s t f`)
    have hpair_sound : ∀ cB cE,
        (cB = (fInQEntryCands DT s f).1 ∨ cB = (fInQEntryCands DT s f).2) →
        (cE = (fInQExitCands DT t f).1 ∨ cE = (fInQExitCands DT t f).2) →
        checkSecPair fi (DT.secLabelOf htf j fi) cB cE = true →
        FTReachable G s t f := by
      intro cB cE hcB hcE hchk
      cases cB with
      | none => simp [checkSecPair] at hchk
      | some bs =>
        rcases bs with ⟨b, sec⟩
        cases cE with
        | none => simp [checkSecPair] at hchk
        | some e =>
          obtain ⟨hb, hbf, rfl, hsb⟩ :=
            fInQEntryCands_sound DT hnl hs_pre hsf _ hcB b sec rfl
          obtain ⟨he, hef, het⟩ := fInQExitCands_sound DT hnl ht_pre htf_ne _ hcE e rfl
          have hbe_inc := (checkSecPair_eq_true_iff DT hC hj hb he hfi_lt hbf hef).mp hchk
          rw [hfi_eq, ftReachable_incision_iff DT hj (Or.inr (List.getElem_mem hb))
            (Or.inr (List.getElem_mem he))] at hbe_inc
          have hbe : FTReachable G (P.verts[b]'hb) (P.verts[e]'he) f := by
            rw [ftReachable_iff]
            refine hbe_inc.mono_set ?_
            intro _ hv
            exact hv.2
          exact ftReachable_iff.mpr
            (((ftReachable_iff.mp hsb).trans (ftReachable_iff.mp hbe)).trans
              (ftReachable_iff.mp het))
    rintro (⟨k, hk, hopt⟩ | ⟨j', hj', hne_j, hopt⟩ | ⟨b, hchild⟩ | hchk1 | hchk2 | hchk3 | hchk4)
    · -- Case 1: boundary subpath `P_b` avoids `f`!
      set Pb := ((DT.bdrySubPaths htf)[k]'hk).path
      obtain ⟨i1, i2, h1, h2, hle⟩ := OptLe_iff.mp hopt
      obtain ⟨hi1, hr1, _⟩ := DirectedPath.firstReach_eq_some_iff.mp h1
      obtain ⟨hi2, hr2, _⟩ := DirectedPath.lastReach_eq_some_iff.mp h2
      have hmid : ReachableIn G ({f}ᶜ : Set V) (Pb.verts[i1]'hi1) (Pb.verts[i2]'hi2) :=
        Pb.reachableIn_of_le hle hi2 fun m hm _ _ (heq : _ = f) ↦
          hf_not_bdry (heq ▸ ((DT.bdrySubPaths htf)[k]'hk).subset_bdry _ (List.getElem_mem hm))
      exact ftReachable_iff.mpr ((hr1.trans hmid).trans hr2)
    · -- Case 2: separator path `P' = (DT.sepPaths htf)[j']` (`j' ≠ j`) avoids `f`!
      set P' := ((DT.sepPaths htf)[j']'hj').path
      have hf_not_P' : f ∉ P'.verts :=
        DT.sepPaths_pairwise_disjoint hhtf_all hj hj' (Ne.symm hne_j)
          (hfi_eq ▸ List.getElem_mem hfi_lt)
      obtain ⟨i1, i2, h1, h2, hle⟩ := OptLe_iff.mp hopt
      obtain ⟨hi1, hr1, _⟩ := DirectedPath.firstReach_eq_some_iff.mp h1
      obtain ⟨hi2, hr2, _⟩ := DirectedPath.lastReach_eq_some_iff.mp h2
      have hmid : ReachableIn G ({f}ᶜ : Set V) (P'.verts[i1]'hi1) (P'.verts[i2]'hi2) :=
        P'.reachableIn_of_le hle hi2 fun m hm _ _ (heq : _ = f) ↦
          hf_not_P' (heq ▸ List.getElem_mem hm)
      exact ftReachable_iff.mpr ((hr1.trans hmid).trans hr2)
    · -- Case 3: child interior `DT.interior (htf ++ [b])` avoids `f`!
      have hcb_all : htf ++ [b] ∈ DT.allPieces :=
        DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl b
      rw [ftReachable_iff]
      refine hchild.mono_set ?_
      intro v hv heq
      have h1 := DT.prefix_home_of_mem_interior hcb_all (Set.mem_singleton_iff.mp heq ▸ hv)
      have := h1.length_le; simp [htf] at this
    · exact hpair_sound _ _ (Or.inl rfl) (Or.inl rfl) hchk1
    · exact hpair_sound _ _ (Or.inl rfl) (Or.inr rfl) hchk2
    · exact hpair_sound _ _ (Or.inr rfl) (Or.inl rfl) hchk3
    · exact hpair_sound _ _ (Or.inr rfl) (Or.inr rfl) hchk4

end FInQCharacterization

end Papers.arxiv_2307_07222
