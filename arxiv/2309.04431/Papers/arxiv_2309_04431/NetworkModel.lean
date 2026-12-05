module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04431.Defs

/-!
# Multiple Unicast Networks, Symbol Propagation, and Examples 1, 4, 5

This module develops the theory of linear network codes on multiple unicast networks from
Section 2 of F. R. Kschischang, F. Manganiello, A. Ravagnani,
and K. Savary, *External Codes for Multiple Unicast Networks via Interference Alignment*
(`arXiv:2309.04431v1`), building on `Papers.arxiv_2309_04431.Defs`:

1. **Stabilization and well-posedness of edge-symbol propagation**
   (`NetworkCode.edgeSymbolAux_eq_edgeSymbol`, `NetworkCode.edgeSymbol_outEdge_source`,
   `NetworkCode.edgeSymbol_outEdge_intermediate`, `NetworkCode.edgeSymbol_unique`): acyclicity
   implies that `edgeSymbolAux` stabilizes by depth `Fintype.card E`, satisfies the local matrix
   law `(y₁, …, y_b) = (x₁, …, x_a) · ℱ_V` at every intermediate node `V ∈ 𝒱*` (`FFAK.tex:316-322`),
   and is the unique edge-evaluation function satisfying the local coding equations.
2. **Linearity, ring-homomorphism transport, and single-shot reception**
   (`NetworkCode.edgeSymbol_add`, `NetworkCode.edgeSymbol_smul`,
   `NetworkCode.singleShotReceived_eq_sum_vecMul`, `NetworkCode.inducedTransferMatrix_map`):
   proof that `y_j = ∑_{i=1}^n x_i F_{i,j}` (`FFAK.tex:393`).
3. **Examples 1, 4, and 5** (`example1Network`, `example4Code1`, `example4Code2`,
   `example5_code1_transferMatrices`, `example5_code2_transferMatrices`): the 2-user network of
   Figures 1 and 2 over `𝔽_3` and the transfer matrices induced by `ℱ₁` and `ℱ₂`.
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

namespace NetworkCode

section Propagation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {N : MultipleUnicastNetwork V E} {Fq : Type*} [Semiring Fq]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem edgeStepRev_transGen_to_vertex {G : DirectedMultigraph V E} {e₁ e₂ : E}
    (h : Relation.TransGen (fun a b : E ↦ G.tgt b = G.src a) e₁ e₂) :
    Relation.TransGen (fun x y : V ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y)
      (G.src e₂) (G.src e₁) := by
  induction h with
  | single h1 => exact Relation.TransGen.single ⟨_, rfl, h1⟩
  | tail _ h2 ih => exact Relation.TransGen.trans (Relation.TransGen.single ⟨_, rfl, h2⟩) ih

private theorem transGen_of_isChain_cons {α : Type*} {R : α → α → Prop} {x y : α}
    {l : List α} (hc : (x :: l).IsChain R) (hy : y ∈ l) :
    Relation.TransGen R x y := by
  induction l generalizing x with
  | nil => cases hy
  | cons z t ih =>
    rcases List.isChain_cons_cons.mp hc with ⟨hxz, hzt⟩
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact Relation.TransGen.single hxz
    · exact Relation.TransGen.trans (Relation.TransGen.single hxz) (ih hzt hyt)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem isChain_revEdgeStep_nodup {G : DirectedMultigraph V E} (hacyc : G.IsAcyclic) :
    ∀ l : List E, l.IsChain (fun a b : E ↦ G.tgt b = G.src a) → l.Nodup
  | [], _ => List.nodup_nil
  | e :: l, hc => by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, isChain_revEdgeStep_nodup hacyc l hc.tail⟩
    have hloop := edgeStepRev_transGen_to_vertex (transGen_of_isChain_cons hc hmem)
    exact (DirectedMultigraph.isAcyclic_iff G).mp hacyc (G.src e) hloop

private theorem edgeSymbolAux_succ_eq_of_chain_bound (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (e : E),
      (∀ l : List E, (e :: l).IsChain (fun a b : E ↦ N.graph.tgt b = N.graph.src a) →
        (e :: l).length ≤ k) →
      edgeSymbolAux (k + 1) F x e = edgeSymbolAux k F x e
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, e, hlen => by
    have hin : N.inDegree (N.graph.src e) = 0 := by
      by_contra hne
      have hpos : 0 < N.inDegree (N.graph.src e) := Nat.pos_of_ne_zero hne
      let e' := N.inEdge (N.graph.src e) ⟨0, hpos⟩
      have hc : [e, e'].IsChain (fun a b : E ↦ N.graph.tgt b = N.graph.src a) :=
        List.isChain_cons_cons.mpr ⟨N.tgt_inEdge _ _, List.isChain_singleton _⟩
      have h2 := hlen [e'] hc
      simp at h2
    rw [edgeSymbolAux_succ, edgeSymbolAux_succ]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · exact Finset.sum_congr rfl fun a _ ↦
        False.elim (Nat.not_lt_zero a.1 (lt_of_lt_of_eq a.isLt hin))
    · rfl
  | k + 2, _, e, hlen => by
    rw [edgeSymbolAux_succ, edgeSymbolAux_succ]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      refine edgeSymbolAux_succ_eq_of_chain_bound F x (k + 1) (Nat.le_add_left 1 k)
        (N.inEdge (N.graph.src e) a) fun l hl ↦ ?_
      have hc : (e :: N.inEdge (N.graph.src e) a :: l).IsChain
          (fun a b : E ↦ N.graph.tgt b = N.graph.src a) :=
        List.isChain_cons_cons.mpr ⟨N.tgt_inEdge _ a, hl⟩
      have hle := hlen (N.inEdge (N.graph.src e) a :: l) hc
      simpa using Nat.succ_le_succ_iff.mp hle
    · rfl

private theorem edgeSymbolAux_eq_card (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    ∀ (d : ℕ), edgeSymbolAux (Fintype.card E + d) F x e =
      edgeSymbolAux (Fintype.card E) F x e
  | 0 => rfl
  | d + 1 => by
    have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    have hstep : edgeSymbolAux (Fintype.card E + d + 1) F x e =
        edgeSymbolAux (Fintype.card E + d) F x e := by
      refine edgeSymbolAux_succ_eq_of_chain_bound F x (Fintype.card E + d) (by omega) e ?_
      intro l hl
      have hnodup : (e :: l).Nodup := isChain_revEdgeStep_nodup N.acyclic (e :: l) hl
      exact hnodup.length_le_card.trans (Nat.le_add_right _ _)
    rw [show Fintype.card E + (d + 1) = Fintype.card E + d + 1 by omega, hstep,
      edgeSymbolAux_eq_card F x e d]

/-- For every edge `e : E` and any depth `fuel ≥ Fintype.card E`, `edgeSymbolAux fuel F x e`
has already stabilized to `F.edgeSymbol x e`. -/
theorem edgeSymbolAux_eq_edgeSymbol (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) {e : E}
    {fuel : ℕ} (hfuel : Fintype.card E ≤ fuel) :
    edgeSymbolAux fuel F x e = F.edgeSymbol x e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [edgeSymbol_def, edgeSymbolAux_eq_card F x e d, ← edgeSymbolAux_eq_card F x e 1]

/-- For every `fuel : ℕ` (`fuel + 1 ≥ 1`), an outgoing edge of a source vertex `S_i` immediately
carries the source input symbol `x i b`. -/
theorem edgeSymbolAux_outEdge_source (fuel : ℕ) (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    (i : Fin N.n) (b : Fin (N.outDegree (N.S i))) :
    edgeSymbolAux (fuel + 1) F x (N.outEdge (N.S i) b) = x i b := by
  rw [edgeSymbolAux_succ, N.src_outEdge]
  have h1 : (∑ i' : Fin N.n, ∑ b' : Fin (N.outDegree (N.S i')),
      if N.outEdge (N.S i') b' = N.outEdge (N.S i) b then x i' b' else 0) = x i b := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        have hne : N.outEdge (N.S i) b' ≠ N.outEdge (N.S i) b :=
          fun h ↦ hb' (N.outEdge_injective (N.S i) h)
        simp [hne]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hne : N.outEdge (N.S i') b' ≠ N.outEdge (N.S i) b := by
        intro h
        have hsrc := congrArg N.graph.src h
        rw [N.src_outEdge, N.src_outEdge] at hsrc
        exact hi' (N.sources_injective hsrc)
      simp [hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have h2 : (∑ b' : Fin (N.outDegree (N.S i)),
      if N.outEdge (N.S i) b' = N.outEdge (N.S i) b then
        ∑ a : Fin (N.inDegree (N.S i)),
          edgeSymbolAux fuel F x (N.inEdge (N.S i) a) * F.localMatrix (N.S i) a b'
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    split_ifs
    · exact Finset.sum_eq_zero fun a _ ↦
        False.elim (Nat.not_lt_zero a.1 (lt_of_lt_of_eq a.isLt (N.inDegree_source i)))
    · rfl
  rw [h1, h2, add_zero]

/-- For every `fuel : ℕ` and every non-source vertex `v`, the symbol propagated by
`edgeSymbolAux (fuel + 1)` along `N.outEdge v b` is the `b`-th linear combination of incoming
edge symbols from `edgeSymbolAux fuel` weighted by `F.localMatrix v`. -/
theorem edgeSymbolAux_outEdge_of_ne_source (fuel : ℕ) (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    {v : V} (hv : ∀ i : Fin N.n, N.S i ≠ v) (b : Fin (N.outDegree v)) :
    edgeSymbolAux (fuel + 1) F x (N.outEdge v b) =
      ∑ a : Fin (N.inDegree v),
        edgeSymbolAux fuel F x (N.inEdge v a) * F.localMatrix v a b := by
  rw [edgeSymbolAux_succ, N.src_outEdge]
  have h1 : (∑ i : Fin N.n, ∑ b' : Fin (N.outDegree (N.S i)),
      if N.outEdge (N.S i) b' = N.outEdge v b then x i b' else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
    have hne : N.outEdge (N.S i) b' ≠ N.outEdge v b := by
      intro h
      have hsrc := congrArg N.graph.src h
      rw [N.src_outEdge, N.src_outEdge] at hsrc
      exact hv i hsrc
    simp [hne]
  have h2 : (∑ b' : Fin (N.outDegree v),
      if N.outEdge v b' = N.outEdge v b then
        ∑ a : Fin (N.inDegree v),
          edgeSymbolAux fuel F x (N.inEdge v a) * F.localMatrix v a b'
      else 0) =
      ∑ a : Fin (N.inDegree v),
        edgeSymbolAux fuel F x (N.inEdge v a) * F.localMatrix v a b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      have hne : N.outEdge v b' ≠ N.outEdge v b := fun h ↦ hb' (N.outEdge_injective v h)
      simp [hne]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  rw [h1, h2, zero_add]

/-- Every source outgoing edge `N.outEdge (N.S i) b` carries the input symbol `x i b`. -/
@[simp]
theorem edgeSymbol_outEdge_source (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    (i : Fin N.n) (b : Fin (N.outDegree (N.S i))) :
    F.edgeSymbol x (N.outEdge (N.S i) b) = x i b := by
  rw [edgeSymbol_def]
  exact edgeSymbolAux_outEdge_source (Fintype.card E) F x i b

/-- At any non-source vertex `v`, the symbol along `N.outEdge v b` equals
`∑ a, F.edgeSymbol x (N.inEdge v a) * F.localMatrix v a b`. -/
theorem edgeSymbol_outEdge_of_ne_source (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    {v : V} (hv : ∀ i : Fin N.n, N.S i ≠ v) (b : Fin (N.outDegree v)) :
    F.edgeSymbol x (N.outEdge v b) =
      ∑ a : Fin (N.inDegree v),
        F.edgeSymbol x (N.inEdge v a) * F.localMatrix v a b := by
  rw [edgeSymbol_def, edgeSymbolAux_outEdge_of_ne_source (Fintype.card E) F x hv b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [edgeSymbolAux_eq_edgeSymbol F x le_rfl]

/-- **Local node processing law (`FFAK.tex:312-322`)**: At every intermediate vertex `v ∈ 𝒱*`,
the symbol emitted on its `b`-th outgoing edge is the `b`-th entry of `(x₁, …, x_a) · ℱ_v`,
where `x_a = F.edgeSymbol x (N.inEdge v a)`. -/
theorem edgeSymbol_outEdge_intermediate (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    {v : V} (hv : v ∈ N.intermediateVertices) (b : Fin (N.outDegree v)) :
    F.edgeSymbol x (N.outEdge v b) =
      ∑ a : Fin (N.inDegree v),
        F.edgeSymbol x (N.inEdge v a) * F.localMatrix v a b :=
  F.edgeSymbol_outEdge_of_ne_source x ((N.mem_intermediateVertices_iff v).mp hv).1 b

/-- **Row-vector node law (`FFAK.tex:316-320`)**: At every intermediate vertex `v ∈ 𝒱*`,
`(y₁, …, y_b) = (x₁, …, x_a) · ℱ_v`. -/
theorem edgeSymbol_outVector_intermediate (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    {v : V} (hv : v ∈ N.intermediateVertices) :
    (fun b : Fin (N.outDegree v) ↦ F.edgeSymbol x (N.outEdge v b)) =
      (fun a : Fin (N.inDegree v) ↦ F.edgeSymbol x (N.inEdge v a)) ᵥ* F.localMatrix v := by
  ext b
  rw [F.edgeSymbol_outEdge_intermediate x hv b]
  rfl

/-- **Uniqueness of edge propagation (`FFAK.tex:312-324`)**: On an acyclic multiple unicast
network, `F.edgeSymbol x` is the unique function `y : E → Fq` matching the source emissions on
source outgoing edges and the local linear coding matrices `ℱ_V` at every intermediate vertex
`V ∈ 𝒱*`. -/
theorem edgeSymbol_unique (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (y : E → Fq)
    (hsrc : ∀ (i : Fin N.n) (b : Fin (N.outDegree (N.S i))),
      y (N.outEdge (N.S i) b) = x i b)
    (hint : ∀ (v : V), v ∈ N.intermediateVertices → ∀ (b : Fin (N.outDegree v)),
      y (N.outEdge v b) = ∑ a : Fin (N.inDegree v), y (N.inEdge v a) * F.localMatrix v a b) :
    y = F.edgeSymbol x := by
  ext e
  induction e using N.acyclic.edgeStep_wf.induction with
  | h e ih =>
    by_cases hs : ∃ i : Fin N.n, N.S i = N.graph.src e
    · rcases hs with ⟨i, hi⟩
      obtain ⟨b, hb⟩ := N.exists_outEdge_of_src_eq hi.symm
      rw [← hb, hsrc i b, F.edgeSymbol_outEdge_source x i b]
    · push Not at hs
      have hv : N.graph.src e ∈ N.intermediateVertices :=
        (N.mem_intermediateVertices_iff (N.graph.src e)).mpr
          ⟨hs, fun j hT ↦ N.terminal_no_outgoing j e hT.symm⟩
      obtain ⟨b, hb⟩ := N.exists_outEdge_of_src_eq (rfl : N.graph.src e = N.graph.src e)
      rw [← hb, hint (N.graph.src e) hv b, F.edgeSymbol_outEdge_intermediate x hv b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hstep : N.graph.tgt (N.inEdge (N.graph.src e) a) = N.graph.src e := N.tgt_inEdge _ a
      rw [ih _ hstep]

private theorem edgeSymbolAux_topOrder_le {topOrder : V → ℕ}
    (htop : ∀ e : E, topOrder (N.graph.src e) < topOrder (N.graph.tgt e))
    (F : NetworkCode N Fq) (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) :
    ∀ (k fuel : ℕ) (e : E),
      topOrder (N.graph.src e) ≤ k → k + 1 ≤ fuel →
      edgeSymbolAux fuel F x e = edgeSymbolAux (k + 1) F x e
  | 0, 0, _, _, hfuel => absurd hfuel (by omega)
  | 0, fuel + 1, e, hk, _ => by
    have hin : N.inDegree (N.graph.src e) = 0 := by
      by_contra hne
      have hpos : 0 < N.inDegree (N.graph.src e) := Nat.pos_of_ne_zero hne
      have hlt := htop (N.inEdge (N.graph.src e) ⟨0, hpos⟩)
      rw [N.tgt_inEdge] at hlt
      omega
    rw [edgeSymbolAux_succ, edgeSymbolAux_succ]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · exact Finset.sum_congr rfl fun a _ ↦
        False.elim (Nat.not_lt_zero a.1 (lt_of_lt_of_eq a.isLt hin))
    · rfl
  | k + 1, 0, _, _, hfuel => absurd hfuel (by omega)
  | k + 1, fuel + 1, e, hk, hfuel => by
    rw [edgeSymbolAux_succ, edgeSymbolAux_succ]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlt := htop (N.inEdge (N.graph.src e) a)
      rw [N.tgt_inEdge] at hlt
      have hle' : topOrder (N.graph.src (N.inEdge (N.graph.src e) a)) ≤ k := by omega
      have h1 := edgeSymbolAux_topOrder_le htop F x k fuel (N.inEdge (N.graph.src e) a) hle'
        (by omega)
      have h2 := edgeSymbolAux_topOrder_le htop F x k (k + 1) (N.inEdge (N.graph.src e) a) hle'
        le_rfl
      rw [h1, h2]
    · rfl

/-- Given any strict topological vertex ordering `topOrder`, `F.edgeSymbol x e` agrees with
`edgeSymbolAux fuel F x e` as soon as `topOrder (N.graph.src e) + 1 ≤ fuel`. -/
theorem edgeSymbol_eq_edgeSymbolAux_of_topOrder (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq)
    (topOrder : V → ℕ) (htop : ∀ e : E, topOrder (N.graph.src e) < topOrder (N.graph.tgt e))
    {e : E} {fuel : ℕ} (hfuel : topOrder (N.graph.src e) + 1 ≤ fuel) :
    F.edgeSymbol x e = edgeSymbolAux fuel F x e := by
  let M := max (Fintype.card E) (topOrder (N.graph.src e) + 1)
  have h1 : edgeSymbolAux M F x e = F.edgeSymbol x e :=
    edgeSymbolAux_eq_edgeSymbol F x (le_max_left _ _)
  have h2 : edgeSymbolAux M F x e =
      edgeSymbolAux (topOrder (N.graph.src e) + 1) F x e :=
    edgeSymbolAux_topOrder_le htop F x (topOrder (N.graph.src e)) M e le_rfl (le_max_right _ _)
  have h3 : edgeSymbolAux fuel F x e =
      edgeSymbolAux (topOrder (N.graph.src e) + 1) F x e :=
    edgeSymbolAux_topOrder_le htop F x (topOrder (N.graph.src e)) fuel e le_rfl hfuel
  rw [← h1, h2, ← h3]

/-- Additivity of `edgeSymbolAux` in the source inputs `x`. -/
theorem edgeSymbolAux_add (fuel : ℕ) (F : NetworkCode N Fq)
    (x y : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    edgeSymbolAux fuel F (fun i a ↦ x i a + y i a) e =
      edgeSymbolAux fuel F x e + edgeSymbolAux fuel F y e := by
  induction fuel generalizing e with
  | zero => simp
  | succ fuel ih =>
    simp only [edgeSymbolAux_succ]
    have h1 : (∑ i : Fin N.n, ∑ b : Fin (N.outDegree (N.S i)),
        if N.outEdge (N.S i) b = e then x i b + y i b else 0) =
      (∑ i : Fin N.n, ∑ b : Fin (N.outDegree (N.S i)),
        if N.outEdge (N.S i) b = e then x i b else 0) +
      (∑ i : Fin N.n, ∑ b : Fin (N.outDegree (N.S i)),
        if N.outEdge (N.S i) b = e then y i b else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    have h2 : (∑ b : Fin (N.outDegree (N.graph.src e)),
        if N.outEdge (N.graph.src e) b = e then
          ∑ a : Fin (N.inDegree (N.graph.src e)),
            edgeSymbolAux fuel F (fun i a ↦ x i a + y i a)
              (N.inEdge (N.graph.src e) a) * F.localMatrix (N.graph.src e) a b
        else 0) =
      (∑ b : Fin (N.outDegree (N.graph.src e)),
        if N.outEdge (N.graph.src e) b = e then
          ∑ a : Fin (N.inDegree (N.graph.src e)),
            edgeSymbolAux fuel F x (N.inEdge (N.graph.src e) a) *
              F.localMatrix (N.graph.src e) a b
        else 0) +
      (∑ b : Fin (N.outDegree (N.graph.src e)),
        if N.outEdge (N.graph.src e) b = e then
          ∑ a : Fin (N.inDegree (N.graph.src e)),
            edgeSymbolAux fuel F y (N.inEdge (N.graph.src e) a) *
              F.localMatrix (N.graph.src e) a b
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ih, add_mul]
      · simp
    rw [h1, h2]
    abel

/-- Additivity of `edgeSymbol` in the source inputs `x`. -/
theorem edgeSymbol_add (F : NetworkCode N Fq)
    (x y : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    F.edgeSymbol (fun i a ↦ x i a + y i a) e = F.edgeSymbol x e + F.edgeSymbol y e := by
  simp only [edgeSymbol_def, edgeSymbolAux_add]

/-- Left-linearity (homogeneity) of `edgeSymbolAux` in the source inputs `x`. -/
theorem edgeSymbolAux_smul (fuel : ℕ) (F : NetworkCode N Fq) (r : Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    edgeSymbolAux fuel F (fun i a ↦ r * x i a) e = r * edgeSymbolAux fuel F x e := by
  induction fuel generalizing e with
  | zero => simp
  | succ fuel ih =>
    simp only [edgeSymbolAux_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ih, mul_assoc]
      · simp

/-- Left-linearity (homogeneity) of `edgeSymbol` in the source inputs `x`. -/
theorem edgeSymbol_smul (F : NetworkCode N Fq) (r : Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    F.edgeSymbol (fun i a ↦ r * x i a) e = r * F.edgeSymbol x e := by
  simp only [edgeSymbol_def, edgeSymbolAux_smul]

/-- Zero source input produces zero symbols on all edges. -/
@[simp]
theorem edgeSymbol_zero (F : NetworkCode N Fq) (e : E) :
    F.edgeSymbol (fun _ _ ↦ 0) e = 0 := by
  have h := F.edgeSymbol_smul 0 (fun _ _ ↦ 0) e
  simp only [zero_mul] at h
  exact h

/-- Linear expansion of `edgeSymbol` across a finite sum of source input families. -/
theorem edgeSymbol_sum {ι : Type*} (s : Finset ι) (F : NetworkCode N Fq)
    (x : ι → ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    F.edgeSymbol (fun i a ↦ ∑ k ∈ s, x k i a) e = ∑ k ∈ s, F.edgeSymbol (x k) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [F.edgeSymbol_add, ih]

/-- **Single-shot end-to-end channel law (`FFAK.tex:393`)**: in one channel use, when source
`S_i` transmits `x_i ∈ 𝔽_q^{∂⁺(S_i)}`, terminal `T_j` observes
`y_j = ∑_{i=1}^n x_i F_{i,j} ∈ 𝔽_q^{∂⁻(T_j)}`. -/
theorem singleShotReceived_eq_sum_vecMul (F : NetworkCode N Fq)
    (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (j : Fin N.n) :
    F.singleShotReceived x j = ∑ i : Fin N.n, x i ᵥ* F.inducedTransferMatrix i j := by
  ext c
  simp only [singleShotReceived_apply, Finset.sum_apply, vecMul, dotProduct,
    inducedTransferMatrix_apply]
  have hx : x = fun i' a' ↦ ∑ i : Fin N.n, ∑ a : Fin (N.outDegree (N.S i)),
      x i a * (if N.outEdge (N.S i') a' = N.outEdge (N.S i) a then 1 else 0) := by
    ext i' a'
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single a']
      · simp
      · intro a _ ha
        have hne : N.outEdge (N.S i') a' ≠ N.outEdge (N.S i') a :=
          fun h ↦ ha (N.outEdge_injective (N.S i') h).symm
        simp [hne]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a'))
    · intro i _ hi
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : N.outEdge (N.S i') a' ≠ N.outEdge (N.S i) a := by
        intro h
        have hsrc := congrArg N.graph.src h
        rw [N.src_outEdge, N.src_outEdge] at hsrc
        exact hi (N.sources_injective hsrc).symm
      simp [hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i'))
  conv_lhs => rw [hx]
  rw [F.edgeSymbol_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.edgeSymbol_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [F.edgeSymbol_smul]

/-- Any ring homomorphism `f : Fq →+* S` commutes with `edgeSymbolAux`. -/
theorem edgeSymbolAux_map {S : Type*} [Semiring S] (f : Fq →+* S) (fuel : ℕ)
    (F : NetworkCode N Fq) (x : ∀ i : Fin N.n, Fin (N.outDegree (N.S i)) → Fq) (e : E) :
    edgeSymbolAux fuel (F.map f) (fun i a ↦ f (x i a)) e = f (edgeSymbolAux fuel F x e) := by
  induction fuel generalizing e with
  | zero => simp
  | succ fuel ih =>
    simp only [edgeSymbolAux_succ, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_mul, ih, map_localMatrix, Matrix.map_apply]
      · simp

/-- Any ring homomorphism `f : Fq →+* S` commutes with `inducedTransferMatrix`. -/
theorem inducedTransferMatrix_map {S : Type*} [Semiring S] (f : Fq →+* S)
    (F : NetworkCode N Fq) (i j : Fin N.n) :
    (F.map f).inducedTransferMatrix i j = (F.inducedTransferMatrix i j).map f := by
  ext a c
  simp only [inducedTransferMatrix_apply, edgeSymbol_def, Matrix.map_apply]
  rw [← F.edgeSymbolAux_map f]
  congr 1
  ext i' a'
  split_ifs <;> simp

/-- For `fuel = 1`, `edgeSymbolAux` on the standard basis input at `(i, a)` evaluates to `1` on
`N.outEdge (N.S i) a` and `0` on all other edges. -/
theorem edgeSymbolAux_one_basis (F : NetworkCode N Fq) (i : Fin N.n)
    (a : Fin (N.outDegree (N.S i))) (e : E) :
    edgeSymbolAux 1 F
      (fun i' a' ↦ if N.outEdge (N.S i') a' = N.outEdge (N.S i) a then 1 else 0) e =
      if N.outEdge (N.S i) a = e then 1 else 0 := by
  simp only [edgeSymbolAux_succ, edgeSymbolAux_zero, zero_mul, Finset.sum_const_zero, ite_self,
    add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      have hne : N.outEdge (N.S i) a' ≠ N.outEdge (N.S i) a :=
        fun h ↦ ha' (N.outEdge_injective (N.S i) h)
      simp [hne]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun a' _ ↦ ?_
    have hne : N.outEdge (N.S i') a' ≠ N.outEdge (N.S i) a := by
      intro h
      have hsrc := congrArg N.graph.src h
      rw [N.src_outEdge, N.src_outEdge] at hsrc
      exact hi' (N.sources_injective hsrc)
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end Propagation

end NetworkCode

/-! ### Examples 1, 4, and 5: 2-User Network Over `𝔽_3` -/

/-- The 12 vertices of the network in Figures 1 and 2 (Example 1):
`0, 1` are `S₁, S₂`; `2..9` are `V₁..V₈`; `10, 11` are `T₁, T₂`. -/
abbrev Example1Vertex : Type := Fin 12

/-- The 16 directed edges of the network in Figures 1 and 2 (Example 1), ordered
so that local incoming/outgoing edge orders match Example 4:
- `0`: `S₁ → V₁`, `1`: `S₁ → V₂`
- `2`: `S₂ → V₃`, `3`: `S₂ → V₄`
- `4`: `V₁ → V₅`, `5`: `V₃ → V₅`, `6`: `V₄ → V₅`
- `7`: `V₂ → V₆`, `8`: `V₃ → V₆`, `9`: `V₄ → V₆`
- `10`: `V₃ → V₇`, `11`: `V₄ → V₈`
- `12`: `V₅ → T₁`, `13`: `V₆ → T₁`
- `14`: `V₇ → T₂`, `15`: `V₈ → T₂`. -/
abbrev Example1Edge : Type := Fin 16

/-- Source map of the 16 edges in Example 1. -/
@[expose] def example1Src : Example1Edge → Example1Vertex :=
  ![0, 0, 1, 1, 2, 4, 5, 3, 4, 5, 4, 5, 6, 7, 8, 9]

/-- Target map of the 16 edges in Example 1. -/
@[expose] def example1Dst : Example1Edge → Example1Vertex :=
  ![2, 3, 4, 5, 6, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11]

/-- Topological level map for Example 1: sources at level `0`, `{V₁..V₄}` at level `1`,
`{V₅..V₈}` at level `2`, terminals at level `3`. -/
@[expose] def example1TopOrder : Example1Vertex → ℕ :=
  ![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]

/-- **Example 1**: The multiple unicast network of Figures 1 and 2 with 2 sources,
2 terminals, and 8 intermediate vertices `V₁, …, V₈`. -/
@[expose] def example1Network : MultipleUnicastNetwork Example1Vertex Example1Edge where
  graph := ⟨example1Src, example1Dst⟩
  acyclic := isAcyclic_of_topOrder _ example1TopOrder (by decide)
  edges := List.finRange 16
  edges_nodup := List.nodup_finRange 16
  mem_edges := List.mem_finRange
  n := 2
  one_le_n := by decide
  S := ![0, 1]
  T := ![10, 11]
  sources_injective := by decide
  terminals_injective := by decide
  disjoint_sources_terminals := disjoint_range_of_ne (by decide)
  source_to_terminal_path i := by
    fin_cases i
    · exact ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl
          (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩
    · exact ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl
          (.cons 14 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩
  source_no_incoming := by decide
  terminal_no_outgoing := by decide
  path_from_source v := by
    fin_cases v
    · exact ⟨0, ⟨.nil 0⟩⟩
    · exact ⟨1, ⟨.nil 1⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl (.nil 2)⟩⟩
    · exact ⟨0, ⟨.cons 1 (Finset.mem_univ _) rfl rfl (.nil 3)⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl (.nil 4)⟩⟩
    · exact ⟨1, ⟨.cons 3 (Finset.mem_univ _) rfl rfl (.nil 5)⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.nil 6))⟩⟩
    · exact ⟨0, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.nil 7))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨1, ⟨.cons 3 (Finset.mem_univ _) rfl rfl
        (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl
          (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl
          (.cons 14 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩⟩
  path_to_terminal v := by
    fin_cases v
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl
          (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl
          (.cons 14 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩⟩
    · exact ⟨0, ⟨.cons 4 (Finset.mem_univ _) rfl rfl
        (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10))⟩⟩
    · exact ⟨0, ⟨.cons 7 (Finset.mem_univ _) rfl rfl
        (.cons 13 (Finset.mem_univ _) rfl rfl (.nil 10))⟩⟩
    · exact ⟨1, ⟨.cons 10 (Finset.mem_univ _) rfl rfl
        (.cons 14 (Finset.mem_univ _) rfl rfl (.nil 11))⟩⟩
    · exact ⟨1, ⟨.cons 11 (Finset.mem_univ _) rfl rfl
        (.cons 15 (Finset.mem_univ _) rfl rfl (.nil 11))⟩⟩
    · exact ⟨0, ⟨.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨0, ⟨.cons 13 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨1, ⟨.cons 14 (Finset.mem_univ _) rfl rfl (.nil 11)⟩⟩
    · exact ⟨1, ⟨.cons 15 (Finset.mem_univ _) rfl rfl (.nil 11)⟩⟩
    · exact ⟨0, ⟨.nil 10⟩⟩
    · exact ⟨1, ⟨.nil 11⟩⟩

/-- **Example 4**: First linear network code
`ℱ₁ = ((1), (1), (1 1 1), (1 1 1), (1; 1; 1), (1; 1; 1), (1), (1))` over `𝔽_3` on
`example1Network`. -/
@[expose] def example4Code1 : NetworkCode example1Network (ZMod 3) where
  localMatrix _ := fun _ _ ↦ 1

/-- **Example 4**: Second linear network code
`ℱ₂ = ((1), (1), (1 1 1), (1 1 1), (1; 1; 1), (1; 1; 2), (1), (1))` over `𝔽_3` on
`example1Network`, differing from `ℱ₁` only at `V₆` (vertex `7`) where the bottom entry (from `V₄`,
incoming index `2`) is `2`. -/
@[expose] def example4Code2 : NetworkCode example1Network (ZMod 3) where
  localMatrix v := fun a _ ↦
    if v = 7 ∧ a.1 = 2 then 2 else 1

/-- **Example 5 (`FFAK.tex:373-380`)**: On `example1Network`, the network code `ℱ₁` induces
`F_{1,1} = F_{2,2} = I_2`, `F_{1,2} = 0`, and `F_{2,1} = ((1, 1), (1, 1))`. -/
theorem example5_code1_transferMatrices :
    (∀ a c : Fin 2,
      example4Code1.inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        if a = c then 1 else 0) ∧
    (∀ a c : Fin 2,
      example4Code1.inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        if a = c then 1 else 0) ∧
    (∀ a c : Fin 2,
      example4Code1.inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) = 0) ∧
    (∀ a c : Fin 2,
      example4Code1.inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) = 1) := by
  decide

/-- **Example 5 (`FFAK.tex:381-390`)**: On `example1Network`, the network code `ℱ₂` induces
`F_{1,1} = F_{2,2} = I_2`, `F_{1,2} = 0`, and `F_{2,1} = ((1, 1), (1, 2))`. -/
theorem example5_code2_transferMatrices :
    (∀ a c : Fin 2,
      example4Code2.inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        if a = c then 1 else 0) ∧
    (∀ a c : Fin 2,
      example4Code2.inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        if a = c then 1 else 0) ∧
    (∀ a c : Fin 2,
      example4Code2.inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) = 0) ∧
    (∀ a c : Fin 2,
      example4Code2.inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        if a = 1 ∧ c = 1 then 2 else 1) := by
  decide

end Papers.arxiv_2309_04431
