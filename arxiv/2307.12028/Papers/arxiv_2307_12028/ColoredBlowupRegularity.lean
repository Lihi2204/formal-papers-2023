module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v1), https://arxiv.org/abs/2307.12028v1, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.Ramsey.BoundedTreewidthHost
public import PaperLib.Combinatorics.HypergraphRegularity.DenseBlowupColoring
public import PaperLib.Combinatorics.HypergraphRegularity.SparseLowerRegularity
public import PaperLib.Combinatorics.EdgeColoring.Vizing


/-!
# Regularity in Colored Blow-Ups and Bounded-Treewidth Host Bridges

This module formalizes the host-graph, density/uniformity, treewidth, and colored blow-up
regularity components of Section 3 (`main.tex`, lines 536–561 and
587–593) under standard Lean axioms together with
`SimpleGraph.berger_boundedTreewidth_universal_host` and
`SimpleGraph.gerke_kohayakawa_rodl_steger_equal_card`:

1. **Theorem 3.1**:
   `exists_host_graph_bounded_treewidth` and `exists_host_graph_bounded_treewidth_fintype`.
2. **Definitions 3.1–3.2**:
   `edgeDensity_ge_of_isLowerDensePair` and `isBipartiteSparseUniform_one_of_all_adj`.
3. **Treewidth and degree of `T ⊠ K_r`**:
   `treewidth_strongProd_completeGraph_le`, `treewidth_strongProd_completeGraph_fin_le`,
   `treewidth_strongProd_completeGraph_fin_add_one_le`, and
   `ncard_neighborSet_strongProd_completeGraph_le`.
4. **Lemma 3.3**:
   `exists_regularity_in_colored_blowup`, `exists_regularity_in_colored_blowup_mul`, and
   `exists_regularity_in_colored_blowup_lam`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset
open scoped SimpleGraph

/-! ### 1. Theorem 3.1: Bounded-Degree Universal Host for Bounded-Treewidth Graphs -/

section HostGraph

private lemma Iso.ncard_neighborSet_eq' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz, fun hw ↦
      ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private noncomputable def comapEquivIso {V W : Type*} (H : SimpleGraph V) (e : V ≃ W) :
    H ≃g H.comap e.symm where
  toEquiv := e
  map_rel_iff' {a b} := by change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b; simp

private lemma comapEquivIso_ncard_le {V W : Type*} {H : SimpleGraph V} (e : V ≃ W) {Δ : ℕ}
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ Δ) (w : W) :
    ((H.comap e.symm).neighborSet w).ncard ≤ Δ := by
  have heq := Iso.ncard_neighborSet_eq' (comapEquivIso H e) (e.symm w)
  rw [show comapEquivIso H e (e.symm w) = w from e.apply_symm_apply w] at heq
  exact heq ▸ hdeg (e.symm w)

private lemma ncard_edgeSet_le_mul_of_ncard_neighborSet_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {d : ℕ} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    2 * G.edgeSet.ncard ≤ Nat.card V * d := by
  classical
  let _ := Fintype.ofFinite V
  calc 2 * G.edgeSet.ncard = 2 * #G.edgeFinset := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    _ = ∑ v : V, G.degree v := (G.sum_degrees_eq_twice_card_edges).symm
    _ ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ by
        simpa [SimpleGraph.ncard_neighborSet] using hdeg v
    _ = Nat.card V * d := by simp [Nat.card_eq_fintype_card]

/-- **Theorem 3.1 (`\label{cor:host-graph-bounded-treewidth}`, `main.tex:538–541`)**:
for every `k, Δ, t ≥ 1`, there exists a constant `C ≥ 1` such that for every `n : ℕ` there is a
graph `Γ` on `N ≤ C * n` vertices with maximum degree at most `C` and `Γ.edgeSet.ncard ≤ C^2 * n`
that is universally `k`-Ramsey for all `≤ n`-vertex graphs `H` of maximum degree `≤ Δ` and
treewidth `≤ t`. -/
theorem exists_host_graph_bounded_treewidth.{u} (k Δ t : ℕ)
    (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      ∃ (N : ℕ) (Γ : SimpleGraph (Fin N)),
        N ≤ C * n ∧
        (∀ v : Fin N, (Γ.neighborSet v).ncard ≤ C) ∧
        (∀ [DecidableRel Γ.Adj], Γ.maxDegree ≤ C) ∧
        Γ.edgeSet.ncard ≤ C ^ 2 * n ∧
        (∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
          ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
            Nat.card V ≤ n →
            (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
            H.treewidth ≤ t →
            H ⊑ c.labelGraph i) ∧
        (∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          Nat.card V ≤ n →
          (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
          H.treewidth ≤ t →
          Γ.IsEdgeRamsey (fun _ : Fin k ↦ H)) := by
  obtain ⟨C, hC, hhost⟩ := SimpleGraph.berger_boundedTreewidth_universal_host k Δ t hk hΔ ht
  refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hbot : ∀ (c : (⊥ : SimpleGraph (Fin 0)).EdgeLabeling (Fin k))
        {V : Type u} [Finite V] (H : SimpleGraph V),
        Nat.card V ≤ 0 → H ⊑ c.labelGraph ⟨0, hk⟩ := fun c {V} _ H hcard ↦ by
      have hempty : IsEmpty V := (Nat.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)).resolve_right
        (not_infinite_iff_finite.mpr ‹Finite V›)
      exact ⟨⟨⟨hempty.elim, fun {x} ↦ hempty.elim x⟩, fun x ↦ hempty.elim x⟩⟩
    exact ⟨0, ⊥, by simp, fun v ↦ v.elim0, fun {_} ↦ by simp, by simp,
      fun c ↦ ⟨⟨0, hk⟩, fun H hc _ _ ↦ hbot c H hc⟩,
      fun H hc _ _ ↦ SimpleGraph.isEdgeRamsey_iff.mpr fun c ↦ ⟨⟨0, hk⟩, hbot c H hc⟩⟩
  · obtain ⟨N, Γ, hN, hdegΓ, huniv⟩ := hhost n (Nat.pos_of_ne_zero hn)
    have hedge : Γ.edgeSet.ncard ≤ C ^ 2 * n := by
      have h2 := ncard_edgeSet_le_mul_of_ncard_neighborSet_le Γ hdegΓ
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      have hNC : N * C ≤ C ^ 2 * n :=
        (Nat.mul_le_mul_right C hN).trans_eq (by ring)
      omega
    have hmax : ∀ [DecidableRel Γ.Adj], Γ.maxDegree ≤ C := fun {_} ↦
      Γ.maxDegree_le_of_forall_degree_le C fun v ↦ (Γ.ncard_neighborSet v ▸ hdegΓ v)
    have hcopy : ∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
        ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          Nat.card V ≤ n → (∀ v : V, (H.neighborSet v).ncard ≤ Δ) → H.treewidth ≤ t →
          H ⊑ c.labelGraph i := fun c ↦ by
      obtain ⟨i, hi⟩ := huniv c
      refine ⟨i, fun {V} _ H hcard hdegH htwH ↦ ?_⟩
      cases nonempty_fintype V
      let e := Fintype.equivFin V
      let iso := comapEquivIso H e
      exact iso.isContained.trans (hi (Fintype.card V) (H.comap e.symm)
        (Nat.card_eq_fintype_card (α := V) ▸ hcard) (comapEquivIso_ncard_le e hdegH)
        (iso.treewidth_eq ▸ htwH))
    exact ⟨N, Γ, hN, hdegΓ, hmax, hedge, hcopy,
      fun H hc hd ht ↦ SimpleGraph.isEdgeRamsey_iff.mpr fun c ↦
        let ⟨i, hi⟩ := hcopy c; ⟨i, hi H hc hd ht⟩⟩

/-- `[Fintype]` / `SimpleGraph.maxDegree` formulation of `exists_host_graph_bounded_treewidth`. -/
theorem exists_host_graph_bounded_treewidth_fintype.{u} (k Δ t : ℕ)
    (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ,
      ∃ (N : ℕ) (Γ : SimpleGraph (Fin N)),
        N ≤ C * n ∧
        (∀ v : Fin N, (Γ.neighborSet v).ncard ≤ C) ∧
        (∀ [DecidableRel Γ.Adj], Γ.maxDegree ≤ C) ∧
        Γ.edgeSet.ncard ≤ C ^ 2 * n ∧
        (∀ c : Γ.EdgeLabeling (Fin k), ∃ i : Fin k,
          ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
            Fintype.card V ≤ n →
            H.maxDegree ≤ Δ →
            H.treewidth ≤ t →
            H ⊑ c.labelGraph i) ∧
        (∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
          Fintype.card V ≤ n →
          H.maxDegree ≤ Δ →
          H.treewidth ≤ t →
          Γ.IsEdgeRamsey (fun _ : Fin k ↦ H)) := by
  obtain ⟨C, hC, hhost⟩ := exists_host_graph_bounded_treewidth.{u} k Δ t hk hΔ ht
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨N, Γ, hN, hdegΓ, hmax, hedge, hcopy, hram⟩ := hhost n
  have hdeg_of : ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → ∀ u : V, (H.neighborSet u).ncard ≤ Δ := fun H _ hdeg u ↦
    (H.ncard_neighborSet u).symm ▸ (H.degree_le_maxDegree u).trans hdeg
  exact ⟨N, Γ, hN, hdegΓ, hmax, hedge, fun c ↦
    let ⟨i, hi⟩ := hcopy c
    ⟨i, fun {V} _ H _ hc hd ht ↦ hi H (by rwa [Nat.card_eq_fintype_card]) (hdeg_of H hd) ht⟩,
    fun {V} _ H _ hc hd ht ↦ hram H (by rwa [Nat.card_eq_fintype_card]) (hdeg_of H hd) ht⟩

end HostGraph

/-! ### 2. Definitions 3.1–3.2: Convenience Bridges for Lower-Dense Pairs & Uniformity -/

section DensityUniformityBridges

/-- Convenience extraction from `SimpleGraph.IsLowerDensePair`. -/
lemma edgeDensity_ge_of_isLowerDensePair {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε α p : ℝ} {X Y X' Y' : Finset V}
    (h : G.IsLowerDensePair ε α p X Y) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hcX : ε * (#X : ℝ) ≤ (#X' : ℝ)) (hcY : ε * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    (α - ε) * p ≤ (G.edgeDensity X' Y' : ℝ) :=
  SimpleGraph.isLowerDensePair_iff.mp h X' hX' Y' hY' hcX hcY

/-- A complete bipartite pair between nonempty disjoint-adjacent vertex subsets `(A, B)` is
`(λ, 1)`-bipartite-sparse-uniform for every `0 < λ` (used for `R ⊠ K_{Cs}` at `p = 1`). -/
theorem isBipartiteSparseUniform_one_of_all_adj {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} {A B : Finset V} (hlam : 0 < lam)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    G.IsBipartiteSparseUniform lam 1 A B := by
  rw [SimpleGraph.isBipartiteSparseUniform_iff]
  intro U hUA W hWB hcU hcW
  have hUpos : 0 < #U :=
    Nat.cast_pos (α := ℝ).mp ((mul_pos hlam (Nat.cast_pos.mpr hAne.card_pos)).trans_le hcU)
  have hWpos : 0 < #W :=
    Nat.cast_pos (α := ℝ).mp ((mul_pos hlam (Nat.cast_pos.mpr hBne.card_pos)).trans_le hcW)
  have hinter : G.interedges U W = U ×ˢ W := by
    ext ⟨u, w⟩; simp only [SimpleGraph.mem_interedges_iff, Finset.mem_product]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hadj u (hUA h.1) w (hWB h.2)⟩⟩
  have hdens : (G.edgeDensity U W : ℝ) = 1 := by
    rw [SimpleGraph.edgeDensity_def, hinter, Finset.card_product]; push_cast
    exact div_self (by positivity)
  rw [hdens]; exact ⟨by linarith, by linarith⟩

end DensityUniformityBridges

/-! ### 3. Treewidth and Degree Bounds for Strong Products `T ⊠ K_r` -/

section TreeProductTreewidth

private def walkNext {I : Type*} {T : SimpleGraph I} {r₀ : I} : ∀ {u : I}, T.Walk u r₀ → I
  | u, .nil => u
  | _, .cons (v := w) _ _ => w

private lemma walkNext_adj_of_ne {I : Type*} {T : SimpleGraph I} {r₀ u : I} (p : T.Walk u r₀)
    (hur : u ≠ r₀) : T.Adj u (walkNext p) := by
  cases p with
  | nil => exact absurd rfl hur
  | cons hadj _ => exact hadj

private lemma isTreeDecomposition_parentBags {I W : Type*} (T : SimpleGraph I) (hT : T.IsTree)
    (r₀ : I) :
    let pathToRoot : ∀ u : I, T.Walk u r₀ := fun u ↦ (hT.existsUnique_path u r₀).choose
    let parent : I → I := fun u ↦ walkNext (pathToRoot u)
    let X : I → Set (I × W) := fun i ↦ ({i, parent i} : Set I) ×ˢ Set.univ
    (T ⊠ (⊤ : SimpleGraph W)).IsTreeDecomposition T X := by
  classical
  intro pathToRoot parent X
  have hpath : ∀ u : I, (pathToRoot u).IsPath := fun u ↦ (hT.existsUnique_path u r₀).choose_spec.1
  have hparent_root : parent r₀ = r₀ := by
    have hnil : pathToRoot r₀ = .nil :=
      (hT.existsUnique_path r₀ r₀).unique (hpath r₀) SimpleGraph.Walk.IsPath.nil
    dsimp only [parent]; rw [hnil]; rfl
  have hparent_step : ∀ {u v : I} (h : T.Adj u v), parent u = v ∨ parent v = u := by
    intro u v huv; have hne : u ≠ v := T.ne_of_adj huv
    by_cases hv : v ∈ (pathToRoot u).support
    · left
      cases hpu : pathToRoot u with
      | nil =>
        rw [hpu, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
        exact absurd hv.symm hne
      | cons hadj p_tail =>
        rename_i next; dsimp only [parent]; rw [hpu]; dsimp only [walkNext]; by_contra hnext_ne
        have hp_cons : (SimpleGraph.Walk.cons hadj p_tail).IsPath := hpu ▸ hpath u
        have hv_tail : v ∈ p_tail.support := by
          rw [hpu, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
          exact hv.resolve_left hne.symm
        let q : T.Walk u r₀ := SimpleGraph.Walk.cons huv (p_tail.dropUntil v hv_tail)
        have hq_path : q.IsPath := by
          refine SimpleGraph.Walk.IsPath.cons (hp_cons.of_cons.dropUntil hv_tail) fun hu_mem ↦ ?_
          have hnd := hp_cons.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (SimpleGraph.Walk.support_dropUntil_subset_support p_tail hv_tail hu_mem)
        have hlen := congrArg SimpleGraph.Walk.length
          ((hT.existsUnique_path u r₀).unique hq_path hp_cons)
        simp only [q, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
        have hidx_pos : 0 < p_tail.support.idxOf v := by
          cases hpt : p_tail with
          | nil =>
            rw [hpt, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv_tail
            exact absurd hv_tail.symm hnext_ne
          | cons _ p'' => rw [SimpleGraph.Walk.support_cons, List.idxOf_cons_ne _ hnext_ne]; omega
        have hlt_len := List.idxOf_lt_length_of_mem hv_tail
        have hdrop_len := SimpleGraph.Walk.length_dropUntil p_tail hv_tail
        rw [SimpleGraph.Walk.length_support] at hlt_len; omega
    · right
      have hq_eq : pathToRoot v = SimpleGraph.Walk.cons huv.symm (pathToRoot u) :=
        (hT.existsUnique_path v r₀).unique (hpath v) (SimpleGraph.Walk.IsPath.cons (hpath u) hv)
      dsimp only [parent]; rw [hq_eq]; rfl
  rw [SimpleGraph.isTreeDecomposition_iff]
  refine ⟨hT, ?_, ?_, ?_⟩
  · ext ⟨i, c⟩; simp only [Set.mem_iUnion, X, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    exact ⟨i, Or.inl rfl⟩
  · rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ hadj; rw [SimpleGraph.strongProd_adj] at hadj
    rcases hadj.2.1 with rfl | hTadj
    · exact ⟨i₁, ⟨Or.inl rfl, trivial⟩, ⟨Or.inl rfl, trivial⟩⟩
    · rcases hparent_step hTadj with hp1 | hp2
      · exact ⟨i₁, ⟨Or.inl rfl, trivial⟩, ⟨Or.inr hp1.symm, trivial⟩⟩
      · exact ⟨i₂, ⟨Or.inr hp2.symm, trivial⟩, ⟨Or.inl rfl, trivial⟩⟩
  · rintro ⟨u, c⟩ ⟨i, hi⟩ ⟨j, hj⟩
    have hu_fib : (u, c) ∈ X u := ⟨Or.inl rfl, trivial⟩
    have hreach_u : ∀ k (hk : (u, c) ∈ X k),
        (T.induce {t : I | (u, c) ∈ X t}).Reachable ⟨k, hk⟩ ⟨u, hu_fib⟩ := fun k hk ↦ by
      rcases hk.1 with rfl | hp
      · exact SimpleGraph.Reachable.refl _
      · by_cases hkr : k = r₀
        · subst hkr
          have hru : u = k := by change u = parent k at hp; rw [hp, hparent_root]
          subst hru; exact SimpleGraph.Reachable.refl _
        · have hadj : T.Adj k u := by
            have := walkNext_adj_of_ne (pathToRoot k) hkr
            change T.Adj k (parent k) at this; rwa [← hp] at this
          exact SimpleGraph.Adj.reachable hadj
    exact (hreach_u i hi).trans (hreach_u j hj).symm

/-- **Treewidth of `T ⊠ K_W`**: every finite tree `T` strong-product with a finite complete graph
on `W` has treewidth at most `2 * Nat.card W - 1`. -/
theorem treewidth_strongProd_completeGraph_le {I W : Type*} [Finite I] [Finite W]
    {T : SimpleGraph I} (hT : T.IsTree) :
    (T ⊠ (⊤ : SimpleGraph W)).treewidth ≤ 2 * Nat.card W - 1 := by
  obtain ⟨r₀⟩ := hT.nonempty
  rw [SimpleGraph.treewidth_le_iff]
  refine SimpleGraph.HasTreewidthLe.of_finite ⟨isTreeDecomposition_parentBags T hT r₀, fun i ↦ ?_⟩
  refine ⟨Set.Finite.prod (Set.toFinite _) Set.finite_univ, ?_⟩
  rw [Set.ncard_prod, Set.ncard_univ]
  have hpair : ({i, walkNext (hT.existsUnique_path i r₀).choose} : Set I).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  have hnc := Nat.mul_le_mul_right (Nat.card W) hpair
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  · have : 1 ≤ Nat.card W := Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨hW, ‹Finite W›⟩)
    exact hnc.trans (by omega)

/-- Specialization of `treewidth_strongProd_completeGraph_le` to `completeGraph (Fin r)`. -/
theorem treewidth_strongProd_completeGraph_fin_le {I : Type*} [Finite I] {T : SimpleGraph I}
    (hT : T.IsTree) (r : ℕ) :
    (T ⊠ SimpleGraph.completeGraph (Fin r)).treewidth ≤ 2 * r - 1 := by
  rw [SimpleGraph.completeGraph_eq_top]
  simpa using treewidth_strongProd_completeGraph_le (W := Fin r) hT

/-- Specialization of `treewidth_strongProd_completeGraph_le` to `Fin (Δ + 1)` (`tw ≤ 2Δ + 1`). -/
theorem treewidth_strongProd_completeGraph_fin_add_one_le {I : Type*} [Finite I] {T : SimpleGraph I}
    (hT : T.IsTree) (Δ : ℕ) :
    (T ⊠ SimpleGraph.completeGraph (Fin (Δ + 1))).treewidth ≤ 2 * Δ + 1 := by
  have h := treewidth_strongProd_completeGraph_fin_le hT (Δ + 1); omega

/-- Degree bound for `T ⊠ K_s`: if every vertex of `T` has degree at most `d`, then every vertex
of `T ⊠ K_s` has degree at most `(d + 1) * s` (in fact `(d + 1) * s - 1`). -/
theorem ncard_neighborSet_strongProd_completeGraph_le {I : Type*} [Finite I] {T : SimpleGraph I}
    {d s : ℕ} (hdeg : ∀ u : I, (T.neighborSet u).ncard ≤ d) (x : I × Fin s) :
    ((T ⊠ SimpleGraph.completeGraph (Fin s)).neighborSet x).ncard ≤ (d + 1) * s := by
  rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.ncard_neighborSet_strongProd]
  have h1 : (T.closedNeighborSet x.1).ncard ≤ d + 1 :=
    (T.ncard_neighborSet_add_one_eq_ncard_closedNeighborSet x.1).symm ▸
      Nat.add_le_add_right (hdeg x.1) 1
  have h2 : ((⊤ : SimpleGraph (Fin s)).closedNeighborSet x.2).ncard ≤ s :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
  exact (Nat.sub_le _ 1).trans (Nat.mul_le_mul h1 h2)

end TreeProductTreewidth

/-! ### 4. Lemma 3.3: Arbitrary-`Δ`, Exact-Equal-Size Regularity in Colored Blow-Ups -/

section ColoredBlowupRegularity

private lemma inv_mul_le_two_mul_div {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) :
    (M : ℝ)⁻¹ * (n : ℝ) ≤ 2 * ((n / M : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv_pos : 1 ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hMn)
  have hmod := (Nat.div_add_mod n M).symm
  have hlt := Nat.mod_lt n hM
  have hreal : (n : ℝ) ≤ 2 * (M : ℝ) * ((n / M : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : n ≤ 2 * M * (n / M))
  calc (M : ℝ)⁻¹ * (n : ℝ) ≤ (M : ℝ)⁻¹ * (2 * (M : ℝ) * ((n / M : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 2 * ((n / M : ℕ) : ℝ) := by field_simp

private lemma half_inv_mul_le_div {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) :
    (1 / (2 * (M : ℝ))) * (n : ℝ) ≤ ((n / M : ℕ) : ℝ) := by
  linarith [inv_mul_le_two_mul_div hM hMn,
    show (1 / (2 * (M : ℝ))) * (n : ℝ) = ((M : ℝ)⁻¹ * (n : ℝ)) / 2 by ring]

private lemma c0_div_le_div_of_bipartiteSparseUniform {V : Type*} {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] {A B : Finset V} {M n : ℕ} {C₀ p : ℝ}
    (hM4 : 4 ≤ M) (hn16 : 16 * M ^ 2 ≤ n) (hMn : M ≤ n) (hA : #A = n) (hB : #B = n)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hC₀_exp : 2 * Real.exp (32 * C₀) ≤ (M : ℝ))
    (hΓ : Γ.IsBipartiteSparseUniform ((M : ℝ)⁻¹) p A B) :
    C₀ / p ≤ ((n / M : ℕ) : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hlam4 : (M : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]; exact_mod_cast hM4
  have h16_lam : 16 / ((M : ℝ)⁻¹) ^ 2 ≤ (n : ℝ) := by
    rw [inv_pow, div_inv_eq_mul]; exact_mod_cast hn16
  have hlog := hΓ.log_div_sixteen_le_mul hA hB (by positivity) hlam4 hp0 hp1 h16_lam
  have hlog_ge : 32 * C₀ ≤ Real.log (1 / (2 * (M : ℝ)⁻¹)) := by
    rw [show 1 / (2 * (M : ℝ)⁻¹) = (M : ℝ) / 2 by field_simp]
    calc 32 * C₀ = Real.log (Real.exp (32 * C₀)) := (Real.log_exp _).symm
      _ ≤ Real.log ((M : ℝ) / 2) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have h2q := inv_mul_le_two_mul_div hM1 hMn
  have hp_mul := mul_le_mul_of_nonneg_left h2q hp0.le
  exact (div_le_iff₀ hp0).mpr (by linarith)

private structure MatchingTower.{u} (r k : ℕ) (ε : ℝ) : Type (u + 1) where
  M : ℕ
  hM : 1 ≤ M
  N₀ : ℕ
  hN₀ : 1 ≤ N₀
  η : ℝ
  hη0 : 0 < η
  hη1 : η ≤ 1
  step : ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
    (M_graph : Fin r → SimpleGraph W),
    (∀ t x, ((M_graph t).neighborSet x).ncard ≤ 1) →
    ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
    Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
    ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
    ∀ {p : ℝ}, 0 < p → p ≤ 1 →
    (∀ ⦃x y : W⦄, (∃ t : Fin r, (M_graph t).Adj x y) →
      Γ.IsBipartiteSparseUniform η p (part x) (part y)) →
    ∀ C : Γ.EdgeLabeling (Fin k),
    ∃ (φ : ∀ t : Fin r, (M_graph t).EdgeLabeling (Fin k)) (U : W → Finset V),
      (∀ x, U x ⊆ part x) ∧
      (∀ x, #(U x) = n / M) ∧ 1 ≤ n / M ∧
      ∀ (t : Fin r) ⦃x y : W⦄ (hxy : (M_graph t).Adj x y),
        (C.labelGraph ((φ t).get x y hxy)).IsLowerDensePair
          ε (1 / (2 * (k : ℝ))) p (U x) (U y)

private noncomputable def buildMatchingTowerStep.{u} (k : ℕ) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) {r : ℕ} (tail : MatchingTower.{u} r k ε) :
    MatchingTower.{u} (r + 1) k ε :=
  let ε_mid : ℝ := min ε (ε / (2 * (tail.M : ℝ)))
  have hε_mid_pos : 0 < ε_mid := by have := tail.hM; positivity
  let gkrs := SimpleGraph.exists_isLowerDensePair_powersetCard.{u}
    (α := 1 / (2 * (k : ℝ))) (ε' := ε_mid) (by positivity)
    (by
      rw [div_le_one (by positivity)]
      linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk])
    hε_mid_pos
  let ε₀ := gkrs.choose; let C₀ := gkrs.choose_spec.choose
  have hε₀ : 0 < ε₀ := gkrs.choose_spec.choose_spec.1
  let single :=
    SimpleGraph.exists_monochromatic_isLowerDensePair_of_bipartiteSparseUniform_le.{u} hk hε₀
  let M₁ := single.choose; have hM₁ : 1 ≤ M₁ := single.choose_spec.1
  let N₁ := single.choose_spec.2.choose; have hN₁ : 1 ≤ N₁ := single.choose_spec.2.choose_spec.1
  let η₁ := single.choose_spec.2.choose_spec.2.choose
  have hη₁0 : 0 < η₁ := single.choose_spec.2.choose_spec.2.choose_spec.1
  let M_head := max M₁ (max 4 ⌈2 * Real.exp (32 * C₀)⌉₊)
  have hM_head4 : 4 ≤ M_head := (le_max_left 4 _).trans (le_max_right M₁ _)
  have hM_head1 : 1 ≤ M_head := by omega
  let η_new : ℝ := min (M_head : ℝ)⁻¹ (min η₁ (min tail.η (tail.η / (2 * (M_head : ℝ)))))
  let M_new := M_head * tail.M
  let N_new := max N₁ (max (16 * M_head ^ 2) (M_head * tail.N₀))
  { M := M_new, hM := Nat.mul_pos hM_head1 tail.hM
    N₀ := N_new, hN₀ := le_trans hN₁ (le_max_left N₁ _), η := η_new
    hη0 := by have := tail.hη0; positivity
    hη1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hM_head1))
    step := by
      intro W V _ _ M_graph hdeg Γ _ part hdisj n hn hcard p hp0 hp1 hΓ C
      classical
      have hn_N₁ : N₁ ≤ n := (le_max_left N₁ _).trans hn
      have hn_16 : 16 * M_head ^ 2 ≤ n := (le_max_left _ _).trans ((le_max_right N₁ _).trans hn)
      have hn_tailN : M_head * tail.N₀ ≤ n :=
        (le_max_right _ _).trans ((le_max_right N₁ _).trans hn)
      have hn_Mhead : M_head ≤ n := (Nat.le_mul_of_pos_right M_head tail.hN₀).trans hn_tailN
      let q : ℕ := n / M_head
      have hq_tailN : tail.N₀ ≤ q := (Nat.le_div_iff_mul_le hM_head1).mpr (by linarith)
      have hq_le_M₁ : q ≤ n / M₁ := Nat.div_le_div_left (le_max_left M₁ _) hM₁
      have hη_Mhead : η_new ≤ (M_head : ℝ)⁻¹ := min_le_left _ _
      have hη_η₁ : η_new ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hη_tail : η_new ≤ tail.η :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hη_half : η_new ≤ (1 / (2 * (M_head : ℝ))) * tail.η := by
        have h1 : η_new ≤ tail.η / (2 * (M_head : ℝ)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith [show tail.η / (2 * (M_head : ℝ)) = (1 / (2 * (M_head : ℝ))) * tail.η by ring]
      have hpair : ∀ x y : W, (M_graph 0).Adj x y →
          ∃ (i : Fin k) (X' Y' : Finset V),
            X' ⊆ part x ∧ Y' ⊆ part y ∧ #X' = q ∧ #Y' = q ∧
            (C.labelGraph i).IsLowerDensePair ε_mid (1 / (2 * (k : ℝ))) p X' Y' := by
        intro x y hxy
        have hΓxy := hΓ ⟨0, hxy⟩
        obtain ⟨i, A', B', hA', hB', hAB_eq, hA'_ge, _, hld₀⟩ :=
          single.choose_spec.2.choose_spec.2.choose_spec.2.2 Γ
            (hdisj ((M_graph 0).ne_of_adj hxy)) hn_N₁ (hcard x) (hcard y) hp0 hp1
            (hΓxy.mono_lam hη_η₁ hp0.le) C
        have hC₀_div : C₀ / p ≤ (q : ℝ) := c0_div_le_div_of_bipartiteSparseUniform
          hM_head4 hn_16 hn_Mhead (hcard x) (hcard y) hp0 hp1
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 4 _).trans (le_max_right M₁ _))))
          (hΓxy.mono_lam hη_Mhead hp0.le)
        have hqA' : q ≤ #A' := hq_le_M₁.trans hA'_ge
        obtain ⟨X', hX'A, Y', hY'B, hX'q, hY'q, hld_mid⟩ :=
          gkrs.choose_spec.choose_spec.2.2 (C.labelGraph i) A' B' q q
            (Disjoint.mono hA' hB' (hdisj ((M_graph 0).ne_of_adj hxy)))
            hp0 hp1 hC₀_div hqA' hC₀_div (hAB_eq ▸ hqA') hld₀
        exact ⟨i, X', Y', hX'A.trans hA', hY'B.trans hB', hX'q, hY'q, hld_mid⟩
      let colXY (x y : W) (hxy : (M_graph 0).Adj x y) := (hpair x y hxy).choose
      let leftXY (x y : W) (hxy : (M_graph 0).Adj x y) := (hpair x y hxy).choose_spec.choose
      let rightXY (x y : W) (hxy : (M_graph 0).Adj x y) :=
        (hpair x y hxy).choose_spec.choose_spec.choose
      have hspecXY (x y : W) (hxy : (M_graph 0).Adj x y) :=
        (hpair x y hxy).choose_spec.choose_spec.choose_spec
      have hunique : ∀ x y₁ y₂ : W, (M_graph 0).Adj x y₁ → (M_graph 0).Adj x y₂ → y₁ = y₂ := by
        intro x y₁ y₂ h₁ h₂; by_contra hne
        have hc := Set.ncard_le_ncard (s := ({y₁, y₂} : Set W)) (t := (M_graph 0).neighborSet x)
          (fun z hz ↦ by rcases hz with rfl | rfl <;> simpa) (Set.toFinite _)
        rw [Set.ncard_pair hne] at hc; exact absurd (hc.trans (hdeg 0 x)) (by omega)
      have hfallback (x : W) : ∃ U₀ : Finset V, U₀ ⊆ part x ∧ #U₀ = q :=
        Finset.exists_subset_card_eq (by rw [hcard x]; exact Nat.div_le_self n M_head)
      let U_mid (x : W) : Finset V :=
        if hex : ∃ y : W, (M_graph 0).Adj x y then
          if WellOrderingRel x hex.choose then leftXY x hex.choose hex.choose_spec
          else rightXY hex.choose x hex.choose_spec.symm
        else (hfallback x).choose
      have hU_mid_sub : ∀ x, U_mid x ⊆ part x := fun x ↦ by
        dsimp only [U_mid]; split_ifs with hex hwo
        · exact (hspecXY x hex.choose hex.choose_spec).1
        · exact (hspecXY hex.choose x hex.choose_spec.symm).2.1
        · exact (hfallback x).choose_spec.1
      have hU_mid_card : ∀ x, #(U_mid x) = q := fun x ↦ by
        dsimp only [U_mid]; split_ifs with hex hwo
        · exact (hspecXY x hex.choose hex.choose_spec).2.2.1
        · exact (hspecXY hex.choose x hex.choose_spec.symm).2.2.2.1
        · exact (hfallback x).choose_spec.2
      let col₀ (x y : W) (hxy : (M_graph 0).Adj x y) : Fin k :=
        if WellOrderingRel x y then colXY x y hxy else colXY y x hxy.symm
      let φ₀ : (M_graph 0).EdgeLabeling (Fin k) :=
        SimpleGraph.EdgeLabeling.mk col₀ fun x y hxy ↦ by
          dsimp only [col₀]
          rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
          · simp [hlt, asymm hlt]
          · exact absurd heq ((M_graph 0).ne_of_adj hxy)
          · simp [hgt, asymm hgt]
      have hU_mid_edge : ∀ x y (hxy : (M_graph 0).Adj x y),
          U_mid x = (if WellOrderingRel x y then leftXY x y hxy else rightXY y x hxy.symm) := by
        intro x y hxy
        have hcases : ∀ y₀ (hy₀ : (M_graph 0).Adj x y₀), y₀ = y →
            (if WellOrderingRel x y₀ then leftXY x y₀ hy₀ else rightXY y₀ x hy₀.symm) =
            (if WellOrderingRel x y then leftXY x y hxy else rightXY y x hxy.symm) := by
          rintro y₀ hy₀ rfl; rfl
        have hex : ∃ y, (M_graph 0).Adj x y := ⟨y, hxy⟩
        dsimp only [U_mid]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact hcases hex.choose hex.choose_spec (hunique x hex.choose y hex.choose_spec hxy)
      have hld_mid : ∀ ⦃x y : W⦄ (hxy : (M_graph 0).Adj x y),
          (C.labelGraph (φ₀.get x y hxy)).IsLowerDensePair
            ε_mid (1 / (2 * (k : ℝ))) p (U_mid x) (U_mid y) := fun x y hxy ↦ by
        change (C.labelGraph (col₀ x y hxy)).IsLowerDensePair
          ε_mid (1 / (2 * (k : ℝ))) p (U_mid x) (U_mid y)
        rw [hU_mid_edge x y hxy, hU_mid_edge y x hxy.symm]; dsimp only [col₀]
        rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
        · simp only [hlt, asymm hlt, ↓reduceIte]; exact (hspecXY x y hxy).2.2.2.2
        · exact absurd heq ((M_graph 0).ne_of_adj hxy)
        · simp only [hgt, asymm hgt, ↓reduceIte]; exact (hspecXY y x hxy.symm).2.2.2.2.symm
      have hΓ_mid : ∀ ⦃x y : W⦄, (∃ t : Fin r, (M_graph t.succ).Adj x y) →
          Γ.IsBipartiteSparseUniform tail.η p (U_mid x) (U_mid y) := by
        rintro x y ⟨t, ht⟩
        have hfrac : ∀ z, (1 / (2 * (M_head : ℝ))) * (#(part z) : ℝ) ≤ (#(U_mid z) : ℝ) :=
          fun z ↦ by rw [hcard z, hU_mid_card z]; exact half_inv_mul_le_div hM_head1 hn_Mhead
        exact (hΓ ⟨t.succ, ht⟩).subset (hU_mid_sub x) (hU_mid_sub y)
          (hfrac x) (hfrac y) hη_half hη_tail hp0.le
      obtain ⟨φ_tail, U_final, hU_sub, hU_card, hU_pos, hU_ld⟩ :=
        tail.step (fun t ↦ M_graph t.succ) (fun t ↦ hdeg t.succ) Γ U_mid
          (fun x y hne ↦ Disjoint.mono (hU_mid_sub x) (hU_mid_sub y) (hdisj hne))
          hq_tailN hU_mid_card hp0 hp1 hΓ_mid C
      have hU_card_fin : ∀ x, #(U_final x) = n / M_new := fun x ↦ by
        rw [hU_card x, show M_new = M_head * tail.M from rfl, Nat.div_div_eq_div_mul]
      have hU_pos_fin : 1 ≤ n / M_new := by
        rw [show M_new = M_head * tail.M from rfl, ← Nat.div_div_eq_div_mul]; exact hU_pos
      refine ⟨Fin.cases φ₀ φ_tail, U_final, fun x ↦ (hU_sub x).trans (hU_mid_sub x),
        hU_card_fin, hU_pos_fin, fun t x y hxy ↦ ?_⟩
      refine Fin.cases ?_ (fun t' hxy' ↦ hU_ld t' hxy') t hxy
      intro hxy₀
      have hq_tailM : tail.M ≤ q := one_mul tail.M ▸ (Nat.le_div_iff_mul_le tail.hM).mp hU_pos
      have hfrac : ∀ z, (1 / (2 * (tail.M : ℝ))) * (#(U_mid z) : ℝ) ≤ (#(U_final z) : ℝ) :=
        fun z ↦ by rw [hU_mid_card z, hU_card z]; exact half_inv_mul_le_div tail.hM hq_tailM
      have hε_div : ε_mid ≤ (1 / (2 * (tail.M : ℝ))) * ε :=
        (min_le_right _ _).trans_eq (by ring)
      exact (hld_mid hxy₀).subset (hU_sub x) (hU_sub y) (hfrac x) (hfrac y) hε_div
        (min_le_left _ _) hp0.le }

private noncomputable def buildMatchingTower.{u} (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ r : ℕ, MatchingTower.{u} r k ε
  | 0 =>
    { M := 1, hM := le_rfl, N₀ := 1, hN₀ := le_rfl, η := 1, hη0 := zero_lt_one, hη1 := le_rfl
      step := fun M_graph _ Γ _ part _ n hn hcard p _ _ _ C ↦
        ⟨fun t ↦ Fin.elim0 t, part, fun _ ↦ Finset.Subset.rfl, fun x ↦ by simp [hcard x],
          by simpa using hn, fun t ↦ Fin.elim0 t⟩ }
  | r + 1 => buildMatchingTowerStep k hk hε (buildMatchingTower k hk hε r)

private lemma exists_powersetCard_subset_of_badPairs_le {Δ m : ℕ} {V : Type*}
    (H : SimpleGraph (Fin m)) (hdeg : ∀ x : Fin m, (H.neighborSet x).ncard ≤ Δ)
    (C : ∀ ⦃x y : Fin m⦄, H.Adj x y → SimpleGraph V)
    [∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y), DecidableRel (C hxy).Adj]
    (hCsymm : ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y), C hxy = C hxy.symm)
    {ε α p β : ℝ} (hβ0 : 0 < β) (hβ_le : β = 1 / (8 * (((Δ + 1 : ℕ) : ℝ) ^ 2)))
    (U₀ : Fin m → Finset V) {q : ℕ} (hqm : ∀ x, q ≤ #(U₀ x))
    (hbad : ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y),
      (#((C hxy).badLowerDensePairs ε α p (U₀ x) (U₀ y) q q) : ℝ) ≤
        β * ((#(U₀ x)).choose q : ℝ) * ((#(U₀ y)).choose q : ℝ)) :
    ∃ U : Fin m → Finset V,
      (∀ x, U x ⊆ U₀ x) ∧ (∀ x, #(U x) = q) ∧
      ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y), (C hxy).IsLowerDensePair ε α p (U x) (U y) := by
  classical
  let N_nbr : ℝ := ((Δ + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N_nbr := by positivity
  let S : Fin m → Finset (Finset V) := fun x ↦ (U₀ x).powersetCard q
  have hS_pos : ∀ x, 0 < #(S x) := fun x ↦ by
    rw [Finset.card_powersetCard]; exact Nat.choose_pos (hqm x)
  have hsum_bad : ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y),
      ∑ X' ∈ S x, (#((S y).filter fun Y' ↦ ¬ (C hxy).IsLowerDensePair ε α p X' Y') : ℝ) ≤
        β * (#(S x) : ℝ) * (#(S y) : ℝ) := fun x y hxy ↦ by
    have hcard_eq :
        ∑ X' ∈ S x, #(S y |>.filter fun Y' ↦ ¬ (C hxy).IsLowerDensePair ε α p X' Y') =
          #((C hxy).badLowerDensePairs ε α p (U₀ x) (U₀ y) q q) := by
      have hbad_eq : (C hxy).badLowerDensePairs ε α p (U₀ x) (U₀ y) q q =
          (S x ×ˢ S y).filter fun P ↦ ¬ (C hxy).IsLowerDensePair ε α p P.1 P.2 := by
        ext ⟨X', Y'⟩
        rw [SimpleGraph.mem_badLowerDensePairs_iff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powersetCard, Finset.mem_powersetCard]; tauto
      rw [hbad_eq, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun X' _ ↦ Finset.card_filter _ _
    rw [← Nat.cast_sum, hcard_eq]
    refine (hbad hxy).trans ?_; rw [Finset.card_powersetCard, Finset.card_powersetCard]
  let GoodPrefix (t : ℕ) (U : Fin m → Finset V) : Prop :=
    (∀ i : Fin m, i.1 < t → U i ∈ S i) ∧
    (∀ i j : Fin m, i.1 < t → j.1 < t → ∀ (hij : H.Adj i j),
      (C hij).IsLowerDensePair ε α p (U i) (U j)) ∧
    (∀ i j : Fin m, i.1 < t → i.1 < j.1 → ∀ (hij : H.Adj i j),
      (#((S j).filter fun Y' ↦ ¬ (C hij).IsLowerDensePair ε α p (U i) Y') : ℝ) ≤
        (2 * N_nbr * β) * (#(S j) : ℝ))
  have hprefix : ∀ t ≤ m, ∃ U : Fin m → Finset V, GoodPrefix t U := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ ↦ ∅, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ _ h _ _ ↦ absurd h (Nat.not_lt_zero _),
        fun _ _ h _ _ ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨U, hU_mem, hU_good, hU_deg⟩ := ih (by omega)
      let x : Fin m := ⟨t, ht⟩
      let pastNbrs := Finset.univ.filter fun i : Fin m ↦ i.1 < t ∧ H.Adj i x
      let futureNbrs := Finset.univ.filter fun y : Fin m ↦ t + 1 ≤ y.1 ∧ H.Adj x y
      have hcard_past : #pastNbrs ≤ Δ := ((Set.ncard_coe_finset _).symm.trans_le
        (Set.ncard_le_ncard (fun i hi ↦ (Finset.mem_filter.mp hi).2.2.symm)
          (Set.toFinite _))).trans (hdeg x)
      have hcard_future : #futureNbrs ≤ Δ := ((Set.ncard_coe_finset _).symm.trans_le
        (Set.ncard_le_ncard (fun y hy ↦ (Finset.mem_filter.mp hy).2.2)
          (Set.toFinite _))).trans (hdeg x)
      let badPast (i : Fin m) : Finset (Finset V) :=
        if hix : H.Adj i x then (S x).filter fun X' ↦ ¬ (C hix).IsLowerDensePair ε α p (U i) X'
        else ∅
      let badFuture (y : Fin m) : Finset (Finset V) :=
        if hxy : H.Adj x y then (S x).filter fun X' ↦ (2 * N_nbr * β) * (#(S y) : ℝ) <
          (#((S y).filter fun Y' ↦ ¬ (C hxy).IsLowerDensePair ε α p X' Y') : ℝ)
        else ∅
      have hbadPast_le : ∀ i ∈ pastNbrs, (#(badPast i) : ℝ) ≤ (2 * N_nbr * β) * (#(S x) : ℝ) :=
        fun i hi ↦ by
          obtain ⟨hi_t, hix⟩ := (Finset.mem_filter.mp hi).2
          dsimp only [badPast]; split_ifs; exact hU_deg i x hi_t hi_t hix
      have hbadFuture_le : ∀ y ∈ futureNbrs, (#(badFuture y) : ℝ) ≤ (#(S x) : ℝ) / (2 * N_nbr) :=
        fun y hy ↦ by
          obtain ⟨_, hxy⟩ := (Finset.mem_filter.mp hy).2
          dsimp only [badFuture]; split_ifs
          set B := (S x).filter fun X' ↦ (2 * N_nbr * β) * (#(S y) : ℝ) <
            (#((S y).filter fun Y' ↦ ¬ (C hxy).IsLowerDensePair ε α p X' Y') : ℝ)
          have hSy_pos : (0 : ℝ) < (#(S y) : ℝ) := Nat.cast_pos.mpr (hS_pos y)
          have hmul_sum : (#B : ℝ) * ((2 * N_nbr * β) * (#(S y) : ℝ)) ≤
              ∑ X' ∈ B, (#((S y).filter fun Y' ↦
                ¬ (C hxy).IsLowerDensePair ε α p X' Y') : ℝ) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun X' hX' ↦ (Finset.mem_filter.mp hX').2.le
          let f := fun X' : Finset V ↦
            (#((S y).filter fun Y' ↦ ¬ (C hxy).IsLowerDensePair ε α p X' Y') : ℝ)
          have hsum_sub : ∑ X' ∈ B, f X' ≤ ∑ X' ∈ S x, f X' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
          have hbound := (hmul_sum.trans hsum_sub).trans (hsum_bad hxy)
          rw [le_div_iff₀ (mul_pos zero_lt_two hN_pos)]
          exact le_of_mul_le_mul_right (by linarith :
            (#B : ℝ) * (2 * N_nbr) * (β * (#(S y) : ℝ)) ≤ (#(S x) : ℝ) * (β * (#(S y) : ℝ)))
            (mul_pos hβ0 hSy_pos)
      let forbidden := pastNbrs.biUnion badPast ∪ futureNbrs.biUnion badFuture
      have hforb_lt : #forbidden < #(S x) := by
        have hSx_pos : (0 : ℝ) < (#(S x) : ℝ) := Nat.cast_pos.mpr (hS_pos x)
        have hΔ_past : (#pastNbrs : ℝ) ≤ N_nbr :=
          Nat.cast_le.mpr (hcard_past.trans (Nat.le_succ Δ))
        have hΔ_fut : (#futureNbrs : ℝ) ≤ N_nbr :=
          Nat.cast_le.mpr (hcard_future.trans (Nat.le_succ Δ))
        have h2Nβ : 2 * N_nbr * β = 1 / (4 * N_nbr) := by
          rw [hβ_le]; change 2 * N_nbr * (1 / (8 * N_nbr ^ 2)) = 1 / (4 * N_nbr)
          field_simp [hN_pos.ne']; norm_num
        have hpast_sum : (#(pastNbrs.biUnion badPast) : ℝ) ≤ (1 / 4 : ℝ) * (#(S x) : ℝ) := by
          have hbi : (#(pastNbrs.biUnion badPast) : ℝ) ≤ ∑ i ∈ pastNbrs, (#(badPast i) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          have hsum : ∑ i ∈ pastNbrs, (#(badPast i) : ℝ) ≤
              (#pastNbrs : ℝ) * ((2 * N_nbr * β) * (#(S x) : ℝ)) :=
            (Finset.sum_le_sum hbadPast_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          have h2 := mul_le_mul_of_nonneg_right hΔ_past
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hN_pos.le) hβ0.le) hSx_pos.le)
          have h3 : N_nbr * ((2 * N_nbr * β) * (#(S x) : ℝ)) = (1 / 4 : ℝ) * (#(S x) : ℝ) := by
            rw [h2Nβ]
            have hcanc : N_nbr * (1 / (4 * N_nbr)) = 1 / 4 := by
              rw [mul_one_div, mul_comm 4 N_nbr]
              nth_rw 1 [← mul_one N_nbr]
              exact mul_div_mul_left 1 4 hN_pos.ne'
            rw [← mul_assoc, hcanc]
          exact ((hbi.trans hsum).trans h2).trans_eq h3
        have hfut_sum : (#(futureNbrs.biUnion badFuture) : ℝ) ≤ (1 / 2 : ℝ) * (#(S x) : ℝ) := by
          have hbi : (#(futureNbrs.biUnion badFuture) : ℝ) ≤
              ∑ y ∈ futureNbrs, (#(badFuture y) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          have hsum : ∑ y ∈ futureNbrs, (#(badFuture y) : ℝ) ≤
              (#futureNbrs : ℝ) * ((#(S x) : ℝ) / (2 * N_nbr)) :=
            (Finset.sum_le_sum hbadFuture_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          have h2 := mul_le_mul_of_nonneg_right hΔ_fut
            (div_nonneg hSx_pos.le (mul_nonneg zero_le_two hN_pos.le))
          have h3 : N_nbr * ((#(S x) : ℝ) / (2 * N_nbr)) = (1 / 2 : ℝ) * (#(S x) : ℝ) := by
            have hcanc : N_nbr * (1 / (2 * N_nbr)) = 1 / 2 := by
              rw [mul_one_div, mul_comm 2 N_nbr]
              nth_rw 1 [← mul_one N_nbr]
              exact mul_div_mul_left 1 2 hN_pos.ne'
            rw [div_eq_mul_one_div (#(S x) : ℝ), mul_left_comm, hcanc, mul_comm]
          exact ((hbi.trans hsum).trans h2).trans_eq h3
        have hu : (#forbidden : ℝ) ≤ (#(pastNbrs.biUnion badPast) : ℝ) +
            (#(futureNbrs.biUnion badFuture) : ℝ) := by exact_mod_cast Finset.card_union_le _ _
        have hsum_le : (1 / 4 : ℝ) * (#(S x) : ℝ) + (1 / 2 : ℝ) * (#(S x) : ℝ) < (#(S x) : ℝ) := by
          linarith
        exact Nat.cast_lt.mp (hu.trans_lt ((add_le_add hpast_sum hfut_sum).trans_lt hsum_le))
      obtain ⟨X', hX'S, hX'not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hX'_not_past := fun h ↦ hX'not (Finset.mem_union_left _ h)
      have hX'_not_fut := fun h ↦ hX'not (Finset.mem_union_right _ h)
      refine ⟨Function.update U x X', ?_, ?_, ?_⟩
      · intro i hi; by_cases hix : i = x
        · subst hix; simpa using hX'S
        · rw [Function.update_of_ne hix]
          exact hU_mem i (by have : i.1 ≠ t := fun h ↦ hix (Fin.ext h); omega)
      · intro i j hi hj hij
        by_cases hix : i = x
        · subst hix; have hj_ne : j ≠ x := (H.ne_of_adj hij).symm
          have hj_lt : j.1 < t := by have : j.1 ≠ t := fun h ↦ hj_ne (Fin.ext h); omega
          rw [Function.update_self, Function.update_of_ne hj_ne]
          have hnot_mem : X' ∉ badPast j := fun h ↦ hX'_not_past (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hij.symm⟩, h⟩)
          dsimp only [badPast] at hnot_mem; split_ifs at hnot_mem with hsym_adj
          · rw [Finset.mem_filter] at hnot_mem; push Not at hnot_mem
            have hpair_ok := (hnot_mem hX'S).symm
            have hCeq : C hsym_adj = C hij := (hCsymm hij).symm
            rw [SimpleGraph.isLowerDensePair_iff] at hpair_ok ⊢
            intro A' hA' B' hB' hcA hcB
            have hd := hpair_ok A' hA' B' hB' hcA hcB
            rw [SimpleGraph.edgeDensity_def] at hd ⊢
            have hinter_eq : (C hsym_adj).interedges A' B' = (C hij).interedges A' B' := by
              ext ⟨a, b⟩; simp [SimpleGraph.mem_interedges_iff, hCeq]
            rwa [hinter_eq] at hd
          · exact absurd hij.symm hsym_adj
        · by_cases hjx : j = x
          · subst hjx; have hi_lt : i.1 < t := by have : i.1 ≠ t := fun h ↦ hix (Fin.ext h); omega
            rw [Function.update_of_ne hix, Function.update_self]
            have hnot_mem : X' ∉ badPast i := fun h ↦ hX'_not_past (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, hij⟩, h⟩)
            dsimp only [badPast] at hnot_mem; split_ifs at hnot_mem
            rw [Finset.mem_filter] at hnot_mem; push Not at hnot_mem; exact hnot_mem hX'S
          · rw [Function.update_of_ne hix, Function.update_of_ne hjx]
            exact hU_good i j (by have : i.1 ≠ t := fun h ↦ hix (Fin.ext h); omega)
              (by have : j.1 ≠ t := fun h ↦ hjx (Fin.ext h); omega) hij
      · intro i j hi hij_lt hij
        by_cases hix : i = x
        · subst hix; have hj_gt : t + 1 ≤ j.1 := by change t < j.1 at hij_lt; omega
          rw [Function.update_self]
          have hnot_mem : X' ∉ badFuture j := fun h ↦ hX'_not_fut (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt, hij⟩, h⟩)
          dsimp only [badFuture] at hnot_mem; split_ifs at hnot_mem
          rw [Finset.mem_filter] at hnot_mem; push Not at hnot_mem; exact hnot_mem hX'S
        · rw [Function.update_of_ne hix]
          exact hU_deg i j (by have : i.1 ≠ t := fun h ↦ hix (Fin.ext h); omega) hij_lt hij
  obtain ⟨U, hU_mem, hU_good, _⟩ := hprefix m le_rfl
  exact ⟨U, fun x ↦ (Finset.mem_powersetCard.mp (hU_mem x x.isLt)).1,
    fun x ↦ (Finset.mem_powersetCard.mp (hU_mem x x.isLt)).2,
    fun x y hxy ↦ hU_good x y x.isLt y.isLt hxy⟩

private lemma exists_regularity_fin.{u}
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {m : ℕ} {V : Type u} [DecidableEq V]
        (H : SimpleGraph (Fin m)), (∀ x : Fin m, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : Fin m → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : Fin m⦄, H.Adj x y →
          Γ.IsBipartiteSparseUniform ((M : ℝ)⁻¹) p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (φ : H.EdgeLabeling (Fin k)) (U : Fin m → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, #(U x) = n / M) ∧ 1 ≤ n / M ∧
          ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (k : ℝ))) p (U x) (U y) := by
  classical
  let β : ℝ := 1 / (8 * (((Δ + 1 : ℕ) : ℝ) ^ 2))
  have hβ0 : 0 < β := by positivity
  have hα_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hα_le : 1 / (2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk]
  let gkrs := SimpleGraph.gerke_kohayakawa_rodl_steger_equal_card.{u} hα_pos hα_le hε hβ0
  let ε₀ := gkrs.choose; let C₀ := gkrs.choose_spec.choose
  have hε₀ : 0 < ε₀ := gkrs.choose_spec.choose_spec.1
  let tow := buildMatchingTower.{u} k hk hε₀ (Δ + 1)
  let K : ℕ := max 4 (max ⌈1 / (tow.M * tow.η)⌉₊ ⌈2 * Real.exp (32 * C₀) / (tow.M : ℝ)⌉₊)
  let M : ℕ := tow.M * K
  have hK4 : 4 ≤ K := le_max_left 4 _
  have hM : 1 ≤ M := Nat.mul_pos tow.hM (by omega)
  have hM4 : 4 ≤ M := (hK4.trans_eq (one_mul K).symm).trans (Nat.mul_le_mul_right K tow.hM)
  have hM_cast : (M : ℝ) = (tow.M : ℝ) * (K : ℝ) := by push_cast [M]; ring
  have hMinv_η : (M : ℝ)⁻¹ ≤ tow.η := by
    have h1 : 1 / (tow.M * tow.η) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 4 _)))
    have h2 : 1 ≤ (K : ℝ) * (tow.M * tow.η) :=
      (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr tow.hM) tow.hη0)).mp h1
    rw [inv_eq_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM), hM_cast]; linarith
  have hM_exp : 2 * Real.exp (32 * C₀) ≤ (M : ℝ) := by
    have h1 : 2 * Real.exp (32 * C₀) / (tow.M : ℝ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 4 _)))
    have h2 := (div_le_iff₀ (Nat.cast_pos.mpr tow.hM)).mp h1
    linarith [hM_cast]
  let N₀ : ℕ := max tow.N₀ (max (16 * M ^ 2) M)
  refine ⟨M, hM, N₀, le_trans tow.hN₀ (le_max_left _ _), ?_⟩
  intro m V _ H hdeg Γ _ part hdisj n hn hcard p hp0 hp1 hΓ C
  have hn_tow : tow.N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_16 : 16 * M ^ 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_M : M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  obtain ⟨c_edge, hc_prop⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (H.colorable_lineGraph_add_one_of_forall_degree_le Δ fun v ↦ (H.ncard_neighborSet v ▸ hdeg v))
  have hc_prop' := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc_prop
  let M_graph (t : Fin (Δ + 1)) : SimpleGraph (Fin m) := c_edge.labelGraph t
  have hM_deg : ∀ t x, ((M_graph t).neighborSet x).ncard ≤ 1 := fun t x ↦ by
    let _ : DecidableRel (M_graph t).Adj := Classical.decRel _
    rw [SimpleGraph.ncard_neighborSet]
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.EdgeLabeling.labelGraph_adj] at hy₁ hy₂
    exact hc_prop' x y₁ y₂ hy₁.1 hy₂.1 (hy₁.2.trans hy₂.2.symm)
  obtain ⟨φ_match, U₀, hU₀_sub, hU₀_card, _, hU₀_ld⟩ := tow.step M_graph hM_deg Γ part hdisj
    hn_tow hcard hp0 hp1
    (fun x y ⟨t, ht⟩ ↦ (hΓ (c_edge.labelGraph_le ht)).mono_lam hMinv_η hp0.le) C
  let colXY (x y : Fin m) (hxy : H.Adj x y) : Fin k :=
    (φ_match (c_edge ⟨s(x, y), hxy⟩)).get x y
      ((SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩)
  have hcolXY_symm : ∀ x y (hxy : H.Adj x y), colXY y x hxy.symm = colXY x y hxy := fun x y hxy ↦ by
    let t₁ := c_edge ⟨s(y, x), hxy.symm⟩; let t₂ := c_edge ⟨s(x, y), hxy⟩
    have ht₁₂ : t₁ = t₂ := congrArg c_edge (Subtype.ext Sym2.eq_swap)
    have h₁ : (M_graph t₁).Adj y x :=
      (SimpleGraph.EdgeLabeling.labelGraph_adj y x).mpr ⟨hxy.symm, rfl⟩
    have h₂ : (M_graph t₂).Adj x y :=
      (SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩
    have haux : ∀ {a b : Fin (Δ + 1)}, a = b →
        ∀ (ha : (M_graph a).Adj x y) (hb : (M_graph b).Adj x y),
          (φ_match a).get x y ha = (φ_match b).get x y hb := by rintro a _ rfl _ _; rfl
    exact (SimpleGraph.EdgeLabeling.get_comm _ _ h₁).trans (haux ht₁₂ h₁.symm h₂)
  let φ : H.EdgeLabeling (Fin k) := SimpleGraph.EdgeLabeling.mk colXY hcolXY_symm
  have hφ_ld : ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y),
      (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
        ε₀ (1 / (2 * (k : ℝ))) p (U₀ x) (U₀ y) := fun x y hxy ↦ by
    rw [SimpleGraph.EdgeLabeling.get_mk _ _ x y hxy]
    exact hU₀_ld (c_edge ⟨s(x, y), hxy⟩)
      ((SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩)
  let q : ℕ := n / M
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hn_M)
  have hq_le_U₀ : ∀ x, q ≤ #(U₀ x) := fun x ↦ by
    rw [hU₀_card x]; change n / (tow.M * K) ≤ n / tow.M
    rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ K
  have hbad : ∀ ⦃x y : Fin m⦄ (hxy : H.Adj x y),
      (#((C.labelGraph (φ.get x y hxy)).badLowerDensePairs
        ε (1 / (2 * (k : ℝ))) p (U₀ x) (U₀ y) q q) : ℝ) ≤
        β * ((#(U₀ x)).choose q : ℝ) * ((#(U₀ y)).choose q : ℝ) := fun x y hxy ↦ by
    have hC₀_div := c0_div_le_div_of_bipartiteSparseUniform
      hM4 hn_16 hn_M (hcard x) (hcard y) hp0 hp1 hM_exp (hΓ hxy)
    have hgk := gkrs.choose_spec.choose_spec.2.2 (C.labelGraph (φ.get x y hxy)) (U₀ x) (U₀ y) q
      (Disjoint.mono (hU₀_sub x) (hU₀_sub y) (hdisj (H.ne_of_adj hxy)))
      hp0 hp1 hC₀_div (hq_le_U₀ x) (hq_le_U₀ y) (hφ_ld hxy)
    have hβ1 : β ≤ 1 := by
      have h1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Δ + 1 by omega)
      dsimp only [β]; rw [div_le_one (by positivity)]; nlinarith
    have hβq_le : β ^ q ≤ β := pow_le_of_le_one hβ0.le hβ1 (by omega)
    have hnn : 0 ≤ ((#(U₀ x)).choose q : ℝ) * ((#(U₀ y)).choose q : ℝ) := by positivity
    refine hgk.trans ?_; nlinarith
  obtain ⟨U, hU_sub, hU_card, hU_ld⟩ := exists_powersetCard_subset_of_badPairs_le H hdeg
    (fun x y hxy ↦ C.labelGraph (φ.get x y hxy))
    (fun x y hxy ↦ by rw [SimpleGraph.EdgeLabeling.get_comm (C := φ) _ _ hxy.symm])
    hβ0 rfl U₀ hq_le_U₀ hbad
  exact ⟨φ, U, fun x ↦ (hU_sub x).trans (hU₀_sub x), hU_card, hq_pos, hU_ld⟩

/-- **Lemma 3.3 (`\label{lem:get-regularity}`, `main.tex:558–561`)** in exact inverse-integer
density form: for all `k ≥ 1`, `Δ : ℕ`, and `ε > 0`, there exist `M ≥ 1` and `N₀ ≥ 1` (setting
`λ := M⁻¹`) such that for every `0 < p ≤ 1`, every finite graph `H` with degree bound `Δ`, and
every `n ≥ N₀`-blow-up `Γ` whose edge-adjacent parts `(part x, part y)` are `(M⁻¹, p)`-uniform,
any `k`-edge-coloring `C` of `Γ` induces a `k`-edge-coloring `φ` of `H` and exact equal-size
subsets `U x ⊆ part x` of order `n / M ≥ 1` (equal to `M⁻¹ * n` whenever `M ∣ n`) such that
`(U x, U y)` is `(ε, 1 / (2k), p)`-lower-dense in `C.labelGraph (φ.get x y hxy)`. -/
theorem exists_regularity_in_colored_blowup.{u}
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
        (H : SimpleGraph W), (∀ x : W, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : W⦄, H.Adj x y →
          Γ.IsBipartiteSparseUniform ((M : ℝ)⁻¹) p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (φ : H.EdgeLabeling (Fin k)) (U : W → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, #(U x) = n / M) ∧ 1 ≤ n / M ∧
          (M ∣ n → ∀ x, (#(U x) : ℝ) = (M : ℝ)⁻¹ * (n : ℝ)) ∧
          ∀ ⦃x y : W⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (k : ℝ))) p (U x) (U y) := by
  obtain ⟨M, hM, N₀, hN₀, hfin⟩ := exists_regularity_fin.{u} hk Δ hε
  refine ⟨M, hM, N₀, hN₀, fun {W V} _ _ H hdeg Γ _ part hdisj {n} hn hcard {p} hp0 hp1 hΓ C ↦ ?_⟩
  classical
  let e := Fintype.equivFin W
  let iso := comapEquivIso H e
  obtain ⟨φ', U', hU'_sub, hU'_card, hU'_pos, hU'_ld⟩ :=
    hfin (H.comap e.symm) (comapEquivIso_ncard_le e hdeg) Γ (part ∘ e.symm)
      (fun i j hij ↦ hdisj (fun h ↦ hij (e.symm.injective h))) hn (fun i ↦ hcard (e.symm i))
      hp0 hp1 (fun i j hij ↦ hΓ hij) C
  let φ : H.EdgeLabeling (Fin k) := φ'.pullback iso.toHom
  refine ⟨φ, U' ∘ e, fun x ↦ by simpa using hU'_sub (e x), fun x ↦ hU'_card (e x), hU'_pos,
    fun hdvd x ↦ SimpleGraph.card_eq_inv_mul_of_dvd hM (hU'_card (e x)) hdvd, fun x y hxy ↦ ?_⟩
  rw [SimpleGraph.EdgeLabeling.get_pullback (C := φ') (f := iso.toEmbedding) x y hxy]
  exact hU'_ld (iso.map_adj_iff.mpr hxy)

/-- Multiple-size specialization (`n = M * m` with `N₀ / M + 1 ≤ m`) of
`exists_regularity_in_colored_blowup`, giving `#(U x) = m` exactly and `(#(U x) : ℝ) = λ * n`. -/
theorem exists_regularity_in_colored_blowup_mul.{u}
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (lam : ℝ), 1 ≤ M ∧ 0 < lam ∧ lam = (M : ℝ)⁻¹ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
        (H : SimpleGraph W), (∀ x : W, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {m : ℕ}, N₀ ≤ M * m → (∀ x, #(part x) = M * m) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : W⦄, H.Adj x y → Γ.IsBipartiteSparseUniform lam p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (φ : H.EdgeLabeling (Fin k)) (U : W → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, #(U x) = m) ∧ 1 ≤ m ∧
          (∀ x, (#(U x) : ℝ) = lam * ((M * m : ℕ) : ℝ)) ∧
          ∀ ⦃x y : W⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (k : ℝ))) p (U x) (U y) := by
  obtain ⟨M, hM, N₀, hN₀, hmain⟩ := exists_regularity_in_colored_blowup.{u} hk Δ hε
  refine ⟨M, (M : ℝ)⁻¹, hM, by positivity, rfl, N₀, hN₀,
    fun {W V} _ _ H hdeg Γ _ part hdisj {m} hm hcard {p} hp0 hp1 hΓ C ↦ ?_⟩
  obtain ⟨φ, U, hU_sub, hU_card, _, hU_mul, hU_ld⟩ :=
    hmain H hdeg Γ part hdisj hm hcard (by exact hp0) (by exact hp1) hΓ C
  have hm_pos : 1 ≤ m := by
    have hMm : 1 ≤ M * m := hN₀.trans hm
    rcases eq_or_ne m 0 with rfl | _ <;> [simp at hMm; omega]
  exact ⟨φ, U, hU_sub, fun x ↦ (hU_card x).trans (Nat.mul_div_cancel_left m (by omega)),
    hm_pos, hU_mul (dvd_mul_right M m), hU_ld⟩

/-- Standard `main.tex:560` formulation of Lemma 3.3:
for every `k, Δ ≥ 2` (in fact all `k ≥ 1, Δ : ℕ`) and `ε > 0`, there exist `λ > 0` (`λ = M⁻¹`)
and `N₀ ≥ 1` such that every `k`-colored `(λ, p)`-uniform blow-up of a bounded-degree graph `H`
with parts of order `n ≥ N₀` (divisible by `M` for exact `#(U x) = λ * n`, and in general
`#(U x) = n / M`) admits an edge coloring `φ` of `H` and subsets `U x ⊆ part x` making every
edge `(ε, 1 / (2k), p)`-lower-dense in color `φ(xy)`. -/
theorem exists_regularity_in_colored_blowup_lam.{u}
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : ℝ) (M N₀ : ℕ), 0 < lam ∧ 1 ≤ M ∧ lam = (M : ℝ)⁻¹ ∧ 1 ≤ N₀ ∧
      ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
        (H : SimpleGraph W), (∀ x : W, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : W⦄, H.Adj x y → Γ.IsBipartiteSparseUniform lam p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (φ : H.EdgeLabeling (Fin k)) (U : W → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, #(U x) = n / M) ∧ 1 ≤ n / M ∧
          (M ∣ n → ∀ x, (#(U x) : ℝ) = lam * (n : ℝ)) ∧
          ∀ ⦃x y : W⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (k : ℝ))) p (U x) (U y) := by
  obtain ⟨M, hM, N₀, hN₀, hmain⟩ := exists_regularity_in_colored_blowup.{u} hk Δ hε
  exact ⟨(M : ℝ)⁻¹, M, N₀, by positivity, hM, rfl, hN₀, hmain⟩

end ColoredBlowupRegularity

end Papers.arxiv_2307_12028
