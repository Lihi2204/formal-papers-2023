module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Papers.arxiv_2307_12028.SeparatorOrdering
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Binary-Tree Partitions into Tree Powers and Product Embeddings

This module formalizes graph powers, Lemma 2.7, and the tree-power
strong-product embedding from Section 2 (`main.tex`, lines 467–493)
of Draganić, Kaufmann, Munhá Correia, Petrova, and Steiner, *Size-Ramsey numbers of structurally
sparse graphs* (`arXiv:2307.12028`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_12028.graphPower`: `k`-th graph power `G^k`.
* `Papers.arxiv_2307_12028.exists_binary_tree_partition_power_of_induce`,
  `Papers.arxiv_2307_12028.exists_binary_tree_partition_power`: Lemma 2.7.
* `Papers.arxiv_2307_12028.exists_tree_strongProd_of_graphPower_binary_tree`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_induce_treewidth_bound`.
-/

public section

open scoped Finset Function SimpleGraph

namespace Papers.arxiv_2307_12028

/-! ### 1. Graph powers and strong-product containment helpers -/

/-- The `k`-th power `G^k` of a simple graph `G`: two distinct vertices are adjacent iff they are
connected by a walk in `G` of length at most `k`. -/
def graphPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ p : G.Walk u v, p.length ≤ k
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma graphPower_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :
    (graphPower G k).Adj u v = (u ≠ v ∧ ∃ p : G.Walk u v, p.length ≤ k) := by
  rfl

@[simp, grind =]
lemma graphPower_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (graphPower G k).Adj u v ↔ u ≠ v ∧ ∃ p : G.Walk u v, p.length ≤ k := by
  rfl

/-- On a connected graph `G`, adjacency in `graphPower G k` is equivalent to `u ≠ v` and
`G.dist u v ≤ k`. -/
theorem graphPower_adj_iff_ne_and_dist_le_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} {u v : V} :
    (graphPower G k).Adj u v ↔ u ≠ v ∧ G.dist u v ≤ k := by
  rw [graphPower_adj]
  refine ⟨fun ⟨hne, p, hp⟩ ↦ ⟨hne, (G.dist_le p).trans hp⟩, fun ⟨hne, hdist⟩ ↦ ⟨hne, ?_⟩⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v; exact ⟨p, hp.le.trans hdist⟩

/-- On a tree `T`, adjacency in `graphPower T k` is equivalent to `u ≠ v` and `T.dist u v ≤ k`. -/
theorem graphPower_adj_iff_ne_and_dist_le_of_isTree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} {u v : V} :
    (graphPower T k).Adj u v ↔ u ≠ v ∧ T.dist u v ≤ k :=
  graphPower_adj_iff_ne_and_dist_le_of_connected hT.connected

private lemma isContained_strongProd_completeGraph_of_map {V W : Type*} [Fintype V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {M : ℕ} (π : V → W)
    (hfiber : ∀ w : W, #(Finset.univ.filter fun v : V ↦ π v = w) ≤ M)
    (hadj : ∀ ⦃x y : V⦄, G.Adj x y → π x = π y ∨ H.Adj (π x) (π y)) :
    G ⊑ H ⊠ SimpleGraph.completeGraph (Fin M) := by
  classical
  have hcard : ∀ w : W, Fintype.card {v : V // π v = w} ≤ M := fun w ↦ by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun v : V ↦ π v = w) (by simp)]
    exact hfiber w
  let emb : ∀ w : W, {v : V // π v = w} ↪ Fin M := fun w ↦
    (Fintype.equivFin {v : V // π v = w}).toEmbedding.trans (Fin.castLEEmb (hcard w))
  let φ : V → W × Fin M := fun v ↦ (π v, emb (π v) ⟨v, rfl⟩)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    rcases Prod.ext_iff.mp hxy with ⟨hw, h2⟩
    have : ∀ (w : W) (hx : π x = w),
        emb w ⟨x, hx⟩ = emb (π y) ⟨y, rfl⟩ → w = π y → x = y := fun _ _ heq hwy ↦ by
      subst hwy; exact congrArg Subtype.val ((emb (π y)).injective heq)
    exact this (π x) rfl h2 hw
  refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
  rw [SimpleGraph.strongProd_adj]
  exact ⟨fun h ↦ G.ne_of_adj hxy (hφ_inj h), hadj hxy, eq_or_ne _ _⟩

private lemma isContained_strongProd_completeGraph_trans {V W₁ W₂ : Type*}
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {a b c : ℕ}
    (h₁ : G ⊑ H₁ ⊠ SimpleGraph.completeGraph (Fin a))
    (h₂ : H₁ ⊑ H₂ ⊠ SimpleGraph.completeGraph (Fin b)) (hc : b * a = c) :
    G ⊑ H₂ ⊠ SimpleGraph.completeGraph (Fin c) := by
  subst hc; rcases h₂ with ⟨g⟩
  let ψ : W₁ × Fin a → W₂ × Fin (b * a) := fun p ↦ ((g p.1).1, finProdFinEquiv ((g p.1).2, p.2))
  have hψ_inj : Function.Injective ψ := fun p q hpq ↦ by
    rcases Prod.ext_iff.mp hpq with ⟨h1, hsnd⟩
    rcases Prod.ext_iff.mp (finProdFinEquiv.injective hsnd) with ⟨h2, hp2⟩
    exact Prod.ext (g.injective (Prod.ext h1 h2)) hp2
  refine SimpleGraph.IsContained.trans h₁ ⟨⟨⟨ψ, fun {p q} hpq ↦ ?_⟩, hψ_inj⟩⟩
  rw [SimpleGraph.strongProd_adj] at hpq ⊢
  refine ⟨fun h ↦ hpq.1 (hψ_inj h), ?_, eq_or_ne _ _⟩
  rcases hpq.2.1 with heq | hadj1
  · exact Or.inl (congrArg (fun u ↦ (g u).1) heq)
  · exact (SimpleGraph.strongProd_adj.mp (g.toHom.map_adj hadj1)).2.1

/-! ### 2. Binary-tree partitions into tree powers -/

/-- The distance exponent `k := ⌈log₂ Δ⌉ + 2` governing the tree power in Lemma 2.7. -/
noncomputable def treePowerStepParam (Δ : ℕ) : ℕ := ⌈Real.logb 2 (Δ : ℝ)⌉₊ + 2

lemma treePowerStepParam_def (Δ : ℕ) :
    treePowerStepParam Δ = ⌈Real.logb 2 (Δ : ℝ)⌉₊ + 2 := by
  rfl

lemma two_le_treePowerStepParam (Δ : ℕ) : 2 ≤ treePowerStepParam Δ := by
  rw [treePowerStepParam_def]; omega

private lemma two_mul_le_pow_treePowerStepParam_sub_one (Δ : ℕ) :
    2 * Δ ≤ 2 ^ (treePowerStepParam Δ - 1) := by
  rw [treePowerStepParam_def,
    show ⌈Real.logb 2 (Δ : ℝ)⌉₊ + 2 - 1 = ⌈Real.logb 2 (Δ : ℝ)⌉₊ + 1 by omega, pow_succ']
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp
  · suffices hle : Δ ≤ 2 ^ ⌈Real.logb 2 (Δ : ℝ)⌉₊ by omega
    have h1 := (Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr hΔ : (0 : ℝ) < Δ)).symm
    have h2 : (2 : ℝ) ^ Real.logb 2 (Δ : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (Δ : ℝ)⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h2; exact_mod_cast h1.trans_le h2

/-- The separator size parameter `s := ⌊k + k * ∑_{i = 0}^{⌈log_{3/2}(n)⌉} (t((2/3)^i n) + 1)⌋₊`
in Lemma 2.7, where `k = treePowerStepParam Δ`. -/
noncomputable def treePowerSepParam (Δ n : ℕ) (t : ℝ → ℝ) : ℕ :=
  ⌊(treePowerStepParam Δ : ℝ) + (treePowerStepParam Δ : ℝ) *
    ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1), (t ((2 / 3 : ℝ) ^ i * (n : ℝ)) + 1)⌋₊

lemma treePowerSepParam_def (Δ n : ℕ) (t : ℝ → ℝ) :
    treePowerSepParam Δ n t = ⌊(treePowerStepParam Δ : ℝ) + (treePowerStepParam Δ : ℝ) *
      ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
        (t ((2 / 3 : ℝ) ^ i * (n : ℝ)) + 1)⌋₊ := by
  rfl

lemma one_le_treePowerSepParam {Δ n : ℕ} {t : ℝ → ℝ} (hn : 1 ≤ n)
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) : 1 ≤ treePowerSepParam Δ n t := by
  rw [treePowerSepParam_def]; apply Nat.le_floor
  have hk : (2 : ℝ) ≤ (treePowerStepParam Δ : ℝ) := by exact_mod_cast two_le_treePowerStepParam Δ
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : 0 ≤ ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1),
      (t ((2 / 3 : ℝ) ^ i * (n : ℝ)) + 1) :=
    Finset.sum_nonneg fun i _ ↦ by
      linarith [ht_nonneg (mul_pos (by positivity : (0 : ℝ) < (2 / 3) ^ i) hn')]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ treePowerStepParam Δ) hsum
  norm_num; linarith

private lemma iso_dist_le {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) (u v : V₁) (hconn : G₁.Connected) : G₂.dist (f u) (f v) ≤ G₁.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  exact (G₂.dist_le (p.map f)).trans (by rw [p.length_map, hp])

private lemma iso_dist_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hconn : G₁.Connected) (u v : V₁) : G₁.dist u v = G₂.dist (e u) (e v) := by
  refine le_antisymm ?_ (iso_dist_le e.toHom u v hconn)
  have h := iso_dist_le e.symm.toHom (e u) (e v) (e.connected_iff.mp hconn)
  change G₁.dist (e.symm (e u)) (e.symm (e v)) ≤ G₂.dist (e u) (e v) at h
  rwa [e.symm_apply_apply, e.symm_apply_apply] at h

private lemma iso_ncard_neighborSet {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (u : V₁) : (G₁.neighborSet u).ncard = (G₂.neighborSet (e u)).ncard := by
  have himg : e '' (G₁.neighborSet u) = G₂.neighborSet (e u) := by
    ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ e.map_rel_iff.mpr hx,
      fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma exists_subset_colored_separation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ} {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ))
    {U : Finset V} (hU : 1 ≤ #U) {C : Fin (treePowerStepParam Δ) → Finset V}
    (hC_disj : Pairwise (Disjoint on C)) (hC_sub : ∀ i, C i ⊆ U) :
    ∃ S A B : Finset V, Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧ S ∪ A ∪ B = U ∧
      #S ≤ treePowerSepParam Δ (Fintype.card V) t ∧ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) ∧
      ∀ i, 2 * #(A ∩ C i) ≤ #(C i) ∧ 2 * #(B ∩ C i) ≤ #(C i) := by
  let _ : Nonempty ↥(U : Set V) :=
    ⟨⟨(Finset.card_pos.mp hU).choose, (Finset.card_pos.mp hU).choose_spec⟩⟩
  let G_U := G.induce (U : Set V)
  let embU : ↥(U : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C_U : Fin (treePowerStepParam Δ) → Finset ↥(U : Set V) := fun i ↦ U.attach.filter (·.1 ∈ C i)
  have hCU_map : ∀ i, (C_U i).map embU = C i := fun i ↦ by
    ext v; simp only [C_U, embU, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx.2,
      fun hv ↦ ⟨⟨v, hC_sub i hv⟩, ⟨Finset.mem_attach _ _, hv⟩, rfl⟩⟩
  have hCU_disj : Pairwise (Disjoint on C_U) := fun i j hij ↦ by
    change Disjoint (C_U i) (C_U j)
    rw [← Finset.disjoint_map embU, hCU_map i, hCU_map j]; exact hC_disj hij
  have htw_U : ∀ W : Finset ↥(U : Set V), 1 ≤ #W →
      ((G_U.induce (W : Set ↥(U : Set V))).treewidth : ℝ) ≤ t (#W : ℝ) := fun W hW ↦ by
    let W' := W.map embU
    have hW'_sub : ∀ y ∈ W', y ∈ U := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩; exact x.2
    let isoW : G_U.induce (W : Set ↥(U : Set V)) ≃g G.induce (W' : Set V) :=
      ⟨{ toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
         invFun := fun y ↦ ⟨⟨y.1, hW'_sub y.1 y.2⟩, by
           rcases Finset.mem_map.mp y.2 with ⟨x, hxW, hval⟩
           exact (Subtype.ext hval : x = ⟨y.1, hW'_sub y.1 y.2⟩) ▸ hxW⟩
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }, fun {_ _} ↦ Iff.rfl⟩
    rw [isoW.treewidth_eq, ← Finset.card_map embU]; exact htw W' ((Finset.card_map embU).symm ▸ hW)
  obtain ⟨S₀, A₀, B₀, hSA₀, hSB₀, hAB₀, hcov₀, hS₀_real, hno_adj₀, hbal₀⟩ :=
    exists_colored_balanced_separation_disjoint_of_induce G_U hCU_disj ht_nonneg ht_mono htw_U
  let S := S₀.map embU; let A := A₀.map embU; let B := B₀.map embU
  have hcov : S ∪ A ∪ B = U := by
    ext v; simp only [S, A, B, embU, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨by rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact x.2, fun hv ↦ ?_⟩
    rcases Finset.mem_union.mp (hcov₀ ▸ Finset.mem_univ (⟨v, hv⟩ : ↥(U : Set V))) with h1 | hB
    · rcases Finset.mem_union.mp h1 with hS | hA
      exacts [Or.inl (Or.inl ⟨⟨v, hv⟩, hS, rfl⟩), Or.inl (Or.inr ⟨⟨v, hv⟩, hA, rfl⟩)]
    · exact Or.inr ⟨⟨v, hv⟩, hB, rfl⟩
  have hS_le : #S ≤ treePowerSepParam Δ (Fintype.card V) t := by
    rw [treePowerSepParam_def]; apply Nat.le_floor
    have hcard_coe : Fintype.card ↥(U : Set V) = #U := Fintype.card_coe U
    rw [hcard_coe] at hS₀_real
    have hcard_S : (#S : ℝ) = (#S₀ : ℝ) := by simp [S]
    have hU_pos_R : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hU
    have hU_le_R : (#U : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ U
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := hU_pos_R.trans_le hU_le_R
    have hlog_le : Real.logb (3 / 2) (#U : ℝ) ≤ Real.logb (3 / 2) (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hU_pos_R hU_le_R) (Real.log_pos (by norm_num)).le
    have hsum1 : ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (#U : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (#U : ℝ)) + 1) ≤
        ∑ j ∈ Finset.range (⌈Real.logb (3 / 2) (#U : ℝ)⌉₊ + 1),
          (t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        linarith [ht_mono (mul_pos (by positivity : (0 : ℝ) < (2 / 3) ^ j) hU_pos_R)
          (mul_le_mul_of_nonneg_left hU_le_R (by positivity))]
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.ceil_mono hlog_le) 1))
      (f := fun j ↦ t ((2 / 3 : ℝ) ^ j * (Fintype.card V : ℝ)) + 1)
      fun j _ _ ↦ by linarith [ht_nonneg (mul_pos (by positivity : (0 : ℝ) < (2 / 3) ^ j) hV_pos)]
    have := mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (Nat.cast_nonneg (treePowerStepParam Δ))
    linarith
  refine ⟨S, A, B, (Finset.disjoint_map embU).mpr hSA₀, (Finset.disjoint_map embU).mpr hSB₀,
    (Finset.disjoint_map embU).mpr hAB₀, hcov, hS_le, fun u hu v hv hadj ↦ ?_, fun i ↦ ?_⟩
  · rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hno_adj₀ x hx y hy hadj
  · have hmap_i : ∀ P : Finset ↥(U : Set V), #(P.map embU ∩ C i) = #(P ∩ C_U i) := fun P ↦ by
      rw [← hCU_map i, ← Finset.map_inter, Finset.card_map]
    rw [hmap_i A₀, hmap_i B₀, ← hCU_map i, Finset.card_map]; exact ⟨(hbal₀ i).1, (hbal₀ i).2.1⟩

private def attachRootedTrees {ι : Type*} {W : ι → Type*}
    (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c) :
    SimpleGraph (Option (Σ c : ι, W c)) where
  Adj x y := match x, y with
    | none, none => False | none, some ⟨c, u⟩ => u = r c | some ⟨c, u⟩, none => u = r c
    | some ⟨c₁, u₁⟩, some ⟨c₂, u₂⟩ => ∃ h : c₁ = c₂, (T c₂).Adj (h ▸ u₁) u₂
  symm := ⟨by rintro (_ | ⟨c₁, u₁⟩) (_ | ⟨c₂, u₂⟩) <;> try exact id
              rintro ⟨h, hadj⟩; cases h; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by rintro (_ | ⟨c, u⟩)
                  · exact id
                  · rintro ⟨h, hadj⟩; cases h; exact (T c).loopless.irrefl u hadj⟩

private def attachChildHom {ι : Type*} {W : ι → Type*}
    (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c) (c : ι) :
    T c →g attachRootedTrees T r := ⟨fun u ↦ some ⟨c, u⟩, fun hadj ↦ ⟨rfl, hadj⟩⟩

private lemma attachRootedTrees_ncard_none {ι : Type*} [Fintype ι] {W : ι → Type*}
    (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c) :
    ((attachRootedTrees T r).neighborSet none).ncard = Fintype.card ι := by
  have heq : (attachRootedTrees T r).neighborSet none =
      Set.range (fun c : ι ↦ (some ⟨c, r c⟩ : Option (Σ c : ι, W c))) := by
    ext (_ | ⟨c, u⟩) <;> simp [attachRootedTrees, eq_comm]
  rw [heq, Set.ncard_range_of_injective fun _ _ h ↦ (Sigma.mk.inj (Option.some.inj h)).1]
  exact Nat.card_eq_fintype_card

private lemma attachRootedTrees_ncard_some {ι : Type*} {W : ι → Type*}
    (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c) (c : ι) (u : W c)
    [Finite ((T c).neighborSet u)] [DecidableEq (W c)] :
    ((attachRootedTrees T r).neighborSet (some ⟨c, u⟩)).ncard =
      ((T c).neighborSet u).ncard + (if u = r c then 1 else 0) := by
  classical
  let f : W c → Option (Σ c' : ι, W c') := fun v ↦ some ⟨c, v⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
  have hiff : ∀ c' v, (∃ h : c = c', (T c').Adj (h ▸ u) v) ↔ ∃ v₀, (T c).Adj u v₀ ∧
      (⟨c, v₀⟩ : Σ c'', W c'') = ⟨c', v⟩ := fun c' v ↦
    ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨v, hadj, rfl⟩,
     fun ⟨v₀, hadj, hmk⟩ ↦ by
       rcases Sigma.mk.inj hmk with ⟨rfl, hv⟩; cases eq_of_heq hv; exact ⟨rfl, hadj⟩⟩
  by_cases hu : u = r c
  · subst hu
    have heq : (attachRootedTrees T r).neighborSet (some ⟨c, r c⟩) =
        insert none (f '' (T c).neighborSet (r c)) := by
      ext (_ | ⟨c', v⟩) <;> simp [SimpleGraph.mem_neighborSet, attachRootedTrees, f, hiff]
    rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Set.ncard_insert_of_notMem (by simp [f]) (Set.toFinite _),
      Set.ncard_image_of_injective _ hf_inj, add_comm]
  · have heq : (attachRootedTrees T r).neighborSet (some ⟨c, u⟩) = f '' (T c).neighborSet u := by
      ext (_ | ⟨c', v⟩) <;> simp [SimpleGraph.mem_neighborSet, attachRootedTrees, hu, f, hiff]
    rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hu, add_zero]
    exact Set.ncard_image_of_injective _ hf_inj

private lemma attachRootedTrees_isTree {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ c, Finite (W c)] (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c)
    (hTree : ∀ c, (T c).IsTree) : (attachRootedTrees T r).IsTree := by
  classical
  let _ := Fintype.ofFinite ι; let _ : ∀ c, Fintype (W c) := fun c ↦ Fintype.ofFinite (W c)
  let G_W := attachRootedTrees T r
  have hreach_none : ∀ w : Option (Σ c : ι, W c), G_W.Reachable none w := by
    rintro (_ | ⟨c, u⟩)
    · exact SimpleGraph.Reachable.refl none
    · obtain ⟨p⟩ := (hTree c).connected (r c) u
      exact (SimpleGraph.Adj.reachable (G := G_W) (u := none) (v := some ⟨c, r c⟩) rfl).trans
        ⟨p.map (attachChildHom T r c)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun x y ↦ (hreach_none x).symm.trans (hreach_none y), ?_⟩
  have hm_pos : ∀ c, 1 ≤ Fintype.card (W c) := fun c ↦ Fintype.card_pos_iff.mpr ⟨r c⟩
  have hdeg_sum_child : ∀ c : ι, ∑ u : W c, (T c).degree u = 2 * (Fintype.card (W c) - 1) := by
    intro c; rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hcard_e := (hTree c).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Set.ncard_def] at hcard_e
    have hefin : (T c).edgeSet.ncard = #(T c).edgeFinset := by
      simpa only [SimpleGraph.coe_edgeFinset] using Set.ncard_coe_finset (T c).edgeFinset
    rw [Set.ncard_def] at hefin; have := hm_pos c; omega
  have hdeg_eq : ∀ w, G_W.degree w = (G_W.neighborSet w).ncard := fun w ↦ by
    have h := Set.ncard_coe_finset (G_W.neighborFinset w)
    rw [G_W.coe_neighborFinset w] at h; exact h.symm
  have hdeg_c : ∀ c u, ((T c).neighborSet u).ncard = (T c).degree u := fun c u ↦ by
    have h := Set.ncard_coe_finset ((T c).neighborFinset u); rwa [(T c).coe_neighborFinset u] at h
  have hsum_G : ∑ w, G_W.degree w = 2 * (∑ c : ι, Fintype.card (W c)) := by
    rw [Fintype.sum_option, hdeg_eq none, attachRootedTrees_ncard_none]
    have hsigma : (∑ x : Σ c : ι, W c, G_W.degree (some x)) =
        ∑ c : ι, (2 * Fintype.card (W c) - 1) := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 : ∑ u : W c, G_W.degree (some ⟨c, u⟩) = (∑ u : W c, (T c).degree u) + 1 := by
        have hcongr : ∀ u : W c, G_W.degree (some ⟨c, u⟩) =
            (T c).degree u + (if u = r c then 1 else 0) := fun u ↦ by
          rw [hdeg_eq, attachRootedTrees_ncard_some, hdeg_c]
        simp_rw [hcongr, Finset.sum_add_distrib]; simp
      have := hm_pos c; have := hdeg_sum_child c; omega
    rw [hsigma, show Fintype.card ι + ∑ c : ι, (2 * Fintype.card (W c) - 1) =
        ∑ c : ι, (1 + (2 * Fintype.card (W c) - 1)) by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by have := hm_pos c; omega
  have htwice := G_W.sum_degrees_eq_twice_card_edges; rw [hsum_G] at htwice
  have hedge_card : Nat.card G_W.edgeSet = ∑ c : ι, Fintype.card (W c) := by
    have hefin : G_W.edgeSet.ncard = #G_W.edgeFinset := by
      simpa only [SimpleGraph.coe_edgeFinset] using Set.ncard_coe_finset G_W.edgeFinset
    have hnc : G_W.edgeSet.ncard = Nat.card G_W.edgeSet := Set.ncard_def G_W.edgeSet; omega
  rw [hedge_card, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]

private lemma attachRootedTrees_dist_none_le {ι : Type*} {W : ι → Type*}
    (T : ∀ c, SimpleGraph (W c)) (r : ∀ c, W c)
    (hTree : ∀ c, (T c).IsTree) (c : ι) (u : W c) :
    (attachRootedTrees T r).dist none (some ⟨c, u⟩) ≤ 1 + (T c).dist (r c) u := by
  obtain ⟨p, hp⟩ := (hTree c).connected.exists_walk_length_eq_dist (r c) u
  have hadj : (attachRootedTrees T r).Adj none (attachChildHom T r c (r c)) := rfl
  refine ((attachRootedTrees T r).dist_le
    (SimpleGraph.Walk.cons hadj (p.map (attachChildHom T r c)))).trans ?_
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map, hp]; omega

private structure TreePowerDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s k : ℕ)
    (U : Finset V) (C : Fin k → Finset V) where
  V_T : Type
  [fintype_VT : Fintype V_T]
  [decEq_VT : DecidableEq V_T]
  T : SimpleGraph V_T
  isTree : T.IsTree
  r : V_T
  isInternal : V_T → Bool
  X : V_T → Finset V
  nonempty_X : ∀ u : V_T, (X u).Nonempty
  disjoint_X : Pairwise (Disjoint on X)
  biUnion_X : Finset.univ.biUnion X = U
  card_X_internal : ∀ u : V_T, isInternal u = true → #(X u) = 2 * s
  card_X_le : ∀ u : V_T, #(X u) ≤ 2 * s
  leaf_ncard : ∀ u : V_T, isInternal u = false →
    (T.neighborSet u).ncard ≤ if u = r then 0 else 1
  deg_r : (T.neighborSet r).ncard ≤ 2
  deg_le : ∀ u : V_T, (T.neighborSet u).ncard ≤ 3
  card_le_internal : Fintype.card V_T ≤
    2 * #(Finset.univ.filter fun u : V_T ↦ isInternal u = true) + 1
  disjoint_color_of_dist : ∀ (i : Fin k) (u : V_T), i.1 + 1 ≤ T.dist r u → Disjoint (X u) (C i)
  adj_dist_le : ∀ ⦃x y : V⦄, G.Adj x y → ∀ (u v : V_T),
    x ∈ X u → y ∈ X v → u = v ∨ (graphPower T k).Adj u v

private lemma exists_treePowerDecomp
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    ∀ (n_u : ℕ) (U : Finset V), #U = n_u → 1 ≤ #U →
      ∀ (C : Fin (treePowerStepParam Δ) → Finset V), Pairwise (Disjoint on C) → (∀ i, C i ⊆ U) →
        (∀ i, #(C i) ≤ 2 ^ i.1 * treePowerSepParam Δ (Fintype.card V) t) →
        Nonempty (TreePowerDecomp G (treePowerSepParam Δ (Fintype.card V) t)
          (treePowerStepParam Δ) U C) := by
  classical
  let k := treePowerStepParam Δ; let s := treePowerSepParam Δ (Fintype.card V) t
  have hk2 : 2 ≤ k := two_le_treePowerStepParam Δ
  refine fun n_u ↦ Nat.strongRecOn n_u fun n_u ih U hcard_U hU_pos C hC_disj hC_sub hC_card ↦ ?_
  have hs_pos : 1 ≤ s := one_le_treePowerSepParam (hU_pos.trans (Finset.card_le_univ U)) ht_nonneg
  by_cases hbase : #U ≤ 2 * s
  · refine ⟨{
      V_T := Unit, T := ⊥, isTree := SimpleGraph.IsTree.of_subsingleton, r := ()
      isInternal := fun _ ↦ false, X := fun _ ↦ U, nonempty_X := fun _ ↦ Finset.card_pos.mp hU_pos
      disjoint_X := fun u v huv ↦ False.elim (huv (Subsingleton.elim u v))
      biUnion_X := by ext; simp
      card_X_internal := fun _ h ↦ by simp at h, card_X_le := fun _ ↦ hbase
      leaf_ncard := fun _ _ ↦ by simp, deg_r := by simp, deg_le := fun _ ↦ by simp
      card_le_internal := by simp, disjoint_color_of_dist := fun _ u hd ↦ by cases u; simp at hd
      adj_dist_le := fun _ _ _ u v _ _ ↦ Or.inl (Subsingleton.elim u v) }⟩
  · push Not at hbase
    obtain ⟨S_sep, A_sep, B_sep, _, _, hAB, hSAB_cov, hS_le, hAB_noadj, hC_bal⟩ :=
      exists_subset_colored_separation G ht_nonneg ht_mono htw hU_pos hC_disj hC_sub
    let i0 : Fin k := ⟨0, by omega⟩
    have hC0_S_sub : C i0 ∪ S_sep ⊆ U := Finset.union_subset (hC_sub i0)
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans hSAB_cov.le)
    have hC0_S_card : #(C i0 ∪ S_sep) ≤ 2 * s := by
      have hC0 : #(C i0) ≤ s := by simpa [i0] using hC_card i0
      have := Finset.card_union_le (C i0) S_sep; omega
    obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq
      (s := U \ (C i0 ∪ S_sep)) (n := 2 * s - #(C i0 ∪ S_sep))
      (by have := Finset.card_sdiff_add_card_eq_card hC0_S_sub; omega)
    let X_r := (C i0 ∪ S_sep) ∪ Extra
    have hXr_sub_U : X_r ⊆ U := Finset.union_subset hC0_S_sub (hExtra_sub.trans Finset.sdiff_subset)
    have hXr_card : #X_r = 2 * s := by
      rw [Finset.card_union_of_disjoint
        (Disjoint.mono_right hExtra_sub disjoint_sdiff_self_right), hExtra_card]; omega
    let part : Bool → Finset V := fun b ↦ cond b (B_sep \ X_r) (A_sep \ X_r)
    have hpart_disj_Xr : ∀ b, Disjoint X_r (part b) := by
      rintro (_ | _) <;> exact disjoint_sdiff_self_right
    have hpart_cov : X_r ∪ part false ∪ part true = U := by
      ext v; simp only [part, Bool.cond_false, Bool.cond_true, Finset.mem_union, Finset.mem_sdiff]
      refine ⟨by rintro ((hX | ⟨hA, _⟩) | ⟨hB, _⟩); exacts [hXr_sub_U hX,
        hSAB_cov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hA),
        hSAB_cov ▸ Finset.mem_union_right _ hB], fun hvU ↦ ?_⟩
      by_cases hvX : v ∈ X_r
      · exact Or.inl (Or.inl hvX)
      · rcases Finset.mem_union.mp (hSAB_cov.symm ▸ hvU) with hSA | hB
        · rcases Finset.mem_union.mp hSA with hS | hA
          · exact False.elim (hvX (Finset.subset_union_left (Finset.mem_union_right _ hS)))
          · exact Or.inl (Or.inr ⟨hA, hvX⟩)
        · exact Or.inr ⟨hB, hvX⟩
    let ι := {b : Bool // (part b).Nonempty}
    let N_Xr : Finset V := X_r.biUnion fun x ↦ (G.neighborSet x).toFinset
    have hN_Xr_card : #N_Xr ≤ 2 * s * Δ := by
      calc #N_Xr ≤ ∑ x ∈ X_r, #((G.neighborSet x).toFinset) := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ X_r, Δ := Finset.sum_le_sum fun x _ ↦ by
            have hnc := Set.ncard_coe_finset ((G.neighborSet x).toFinset)
            rw [Set.coe_toFinset] at hnc; exact hnc.symm.trans_le (hdeg x)
        _ = 2 * s * Δ := by simp [hXr_card]
    let prevUnion : Finset V → Finset V := fun W ↦
      (Finset.univ.filter fun p : Fin k ↦ 1 ≤ p.1).biUnion fun p ↦ C p ∩ W
    let C_child : Finset V → Fin k → Finset V := fun W j ↦
      if hj : j.1 + 1 < k then C ⟨j.1 + 1, hj⟩ ∩ W else (N_Xr ∩ W) \ prevUnion W
    have hchild_exists : ∀ c : ι,
        Nonempty (TreePowerDecomp G s k (part c.1) (C_child (part c.1))) := fun c ↦ by
      have hpart_lt : #(part c.1) < n_u := by
        have hsub : X_r ∪ part c.1 ⊆ U := by
          rcases c with ⟨_ | _, _⟩ <;>
            exact Finset.union_subset hXr_sub_U (fun v hv ↦ hpart_cov ▸ by simp [hv])
        have hcard_u := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (hpart_disj_Xr c.1), hXr_card] at hcard_u; omega
      have hCc_sub : ∀ j : Fin k, C_child (part c.1) j ⊆ part c.1 := fun j ↦ by
        dsimp only [C_child]; split_ifs
        exacts [Finset.inter_subset_right, Finset.sdiff_subset.trans Finset.inter_subset_right]
      have hCc_disj : Pairwise (Disjoint on C_child (part c.1)) := fun j₁ j₂ hj_ne ↦ by
        dsimp only [Function.onFun, C_child]; split_ifs with h₁ h₂ h₂
        · refine (hC_disj fun heq ↦ hj_ne (Fin.ext (by simpa using congrArg Fin.val heq))).mono
            Finset.inter_subset_left Finset.inter_subset_left
        · exact Disjoint.mono_left (Finset.subset_biUnion_of_mem (fun p ↦ C p ∩ part c.1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)) disjoint_sdiff_self_right
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem (fun p ↦ C p ∩ part c.1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)) disjoint_sdiff_self_left
        · exfalso; apply hj_ne; ext; omega
      have hCc_card : ∀ j : Fin k, #(C_child (part c.1) j) ≤ 2 ^ j.1 * s := fun j ↦ by
        dsimp only [C_child]; split_ifs with hj
        · let p_idx : Fin k := ⟨j.1 + 1, hj⟩
          have hhalf : 2 * #(part c.1 ∩ C p_idx) ≤ #(C p_idx) := by
            rcases c with ⟨_ | _, _⟩ <;>
              exact (Nat.mul_le_mul_left 2 (Finset.card_le_card
                (Finset.inter_subset_inter_right Finset.sdiff_subset))).trans
                (by first | exact (hC_bal p_idx).1 | exact (hC_bal p_idx).2)
          have hp_card : #(C p_idx) ≤ 2 * (2 ^ j.1 * s) := by
            simpa [p_idx, pow_succ', mul_assoc] using hC_card p_idx
          change #(C p_idx ∩ part c.1) ≤ 2 ^ j.1 * s; rw [Finset.inter_comm]; omega
        · have hj_eq : j.1 = k - 1 := by omega
          have hle1 : #((N_Xr ∩ part c.1) \ prevUnion (part c.1)) ≤ #N_Xr :=
            (Finset.card_le_card Finset.sdiff_subset).trans
              (Finset.card_le_card Finset.inter_subset_left)
          calc #((N_Xr ∩ part c.1) \ prevUnion (part c.1)) ≤ 2 * s * Δ := hle1.trans hN_Xr_card
            _ = (2 * Δ) * s := by ring
            _ ≤ 2 ^ (k - 1) * s :=
              Nat.mul_le_mul_right s (two_mul_le_pow_treePowerStepParam_sub_one Δ)
            _ = 2 ^ j.1 * s := by rw [hj_eq]
      exact ih #(part c.1) hpart_lt (part c.1) rfl (Finset.card_pos.mpr c.2)
        (C_child (part c.1)) hCc_disj hCc_sub hCc_card
    let D : ∀ c : ι, TreePowerDecomp G s k (part c.1) (C_child (part c.1)) :=
      fun c ↦ (hchild_exists c).some
    let _ : ∀ c, Fintype (D c).V_T := fun c ↦ (D c).fintype_VT
    let _ : ∀ c, DecidableEq (D c).V_T := fun c ↦ (D c).decEq_VT
    let W_type := Option (Σ c : ι, (D c).V_T)
    let T_W := attachRootedTrees (fun c ↦ (D c).T) (fun c ↦ (D c).r)
    have hTW_tree : T_W.IsTree :=
      attachRootedTrees_isTree (fun c ↦ (D c).T) (fun c ↦ (D c).r) (fun c ↦ (D c).isTree)
    let isInt_W : W_type → Bool := fun w ↦
      match w with | none => true | some ⟨c, u⟩ => (D c).isInternal u
    let X_W : W_type → Finset V := fun w ↦ match w with | none => X_r | some ⟨c, u⟩ => (D c).X u
    have hX_sub : ∀ (c : ι) (u : (D c).V_T), (D c).X u ⊆ part c.1 := fun c u ↦
      (Finset.subset_biUnion_of_mem (D c).X (Finset.mem_univ u)).trans (D c).biUnion_X.le
    have hXW_disj : Pairwise (Disjoint on X_W) := by
      rintro (_ | ⟨c₁, u₁⟩) (_ | ⟨c₂, u₂⟩) hne
      · exact False.elim (hne rfl)
      · exact (hpart_disj_Xr c₂.1).mono_right (hX_sub c₂ u₂)
      · exact ((hpart_disj_Xr c₁.1).mono_right (hX_sub c₁ u₁)).symm
      · by_cases hc : c₁ = c₂
        · subst hc; exact (D c₁).disjoint_X fun hu ↦ hne (by subst hu; rfl)
        · rcases c₁ with ⟨_ | _, _⟩ <;> rcases c₂ with ⟨_ | _, _⟩ <;>
            first | exact False.elim (hc (Subtype.ext rfl))
                  | exact (hAB.mono Finset.sdiff_subset Finset.sdiff_subset).mono
                      (hX_sub _ u₁) (hX_sub _ u₂)
                  | exact (hAB.mono Finset.sdiff_subset Finset.sdiff_subset).symm.mono
                      (hX_sub _ u₁) (hX_sub _ u₂)
    have hXW_biUnion : Finset.univ.biUnion X_W = U := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨?_, fun hvU ↦ ?_⟩
      · rintro ⟨_ | ⟨c, u⟩, hvu⟩
        · exact hXr_sub_U hvu
        · have hmem : v ∈ part c.1 := hX_sub c u hvu
          rw [← hpart_cov]; rcases c with ⟨_ | _, _⟩ <;> simp [hmem]
      · rcases Finset.mem_union.mp (hpart_cov.symm ▸ hvU) with hX_or_f | ht
        · rcases Finset.mem_union.mp hX_or_f with hvX | hf
          · exact ⟨none, hvX⟩
          · obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp ((D ⟨false, ⟨v, hf⟩⟩).biUnion_X.symm ▸ hf)
            exact ⟨some ⟨⟨false, ⟨v, hf⟩⟩, u⟩, hvu⟩
        · obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp ((D ⟨true, ⟨v, ht⟩⟩).biUnion_X.symm ▸ ht)
          exact ⟨some ⟨⟨true, ⟨v, ht⟩⟩, u⟩, hvu⟩
    refine ⟨{
      V_T := W_type, T := T_W, isTree := hTW_tree, r := none, isInternal := isInt_W, X := X_W
      nonempty_X := by
        rintro (_ | ⟨c, v⟩)
        exacts [Finset.card_pos.mp (by rw [hXr_card]; omega), (D c).nonempty_X v]
      disjoint_X := hXW_disj, biUnion_X := hXW_biUnion
      card_X_internal := by rintro (_ | ⟨c, v⟩) hu; exacts [hXr_card, (D c).card_X_internal v hu]
      card_X_le := by rintro (_ | ⟨c, v⟩); exacts [hXr_card.le, (D c).card_X_le v]
      leaf_ncard := by
        rintro (_ | ⟨c, v⟩) hv
        · simp [isInt_W] at hv
        · have hne : (some ⟨c, v⟩ : W_type) ≠ none := Option.some_ne_none _
          change (T_W.neighborSet (some ⟨c, v⟩)).ncard ≤
            if (some ⟨c, v⟩ : W_type) = none then 0 else 1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, attachRootedTrees_ncard_some]
          have hle := (D c).leaf_ncard v hv; split_ifs at hle ⊢ <;> omega
      deg_r := by
        rw [attachRootedTrees_ncard_none]; exact (Fintype.card_subtype_le _).trans (by simp)
      deg_le := by
        rintro (_ | ⟨c, v⟩)
        · rw [attachRootedTrees_ncard_none]; exact (Fintype.card_subtype_le _).trans (by simp)
        · rw [attachRootedTrees_ncard_some]; split_ifs with hv
          · subst hv; have := (D c).deg_r; omega
          · exact (D c).deg_le v
      card_le_internal := by
        let I_sub := Finset.univ.filter fun p : Σ c : ι, (D c).V_T ↦ (D p.1).isInternal p.2 = true
        have herase : (Finset.univ.filter fun w : W_type ↦ isInt_W w = true).erase none =
            I_sub.map ⟨some, Option.some_injective _⟩ := by
          ext (_ | ⟨c, v⟩) <;> simp [I_sub, isInt_W]
        have hI_eq : #(Finset.univ.filter fun w : W_type ↦ isInt_W w = true) = 1 +
            ∑ c : ι, #(Finset.univ.filter fun v : (D c).V_T ↦ (D c).isInternal v = true) := by
          have h1 := Finset.card_erase_add_one
            (show none ∈ Finset.univ.filter fun w : W_type ↦ isInt_W w = true by simp [isInt_W])
          rw [herase, Finset.card_map] at h1
          have hI_sum : #I_sub =
              ∑ c : ι, #(Finset.univ.filter fun v : (D c).V_T ↦ (D c).isInternal v = true) := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun c _ ↦ by
              rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          omega
        have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ (D c).card_le_internal
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          ← Finset.mul_sum] at hsum
        have hι : Fintype.card ι ≤ 2 := (Fintype.card_subtype_le _).trans (by simp)
        rw [Fintype.card_option, Fintype.card_sigma, hI_eq]; omega
      disjoint_color_of_dist := by
        rintro i (_ | ⟨c, v⟩) hdist
        · rw [SimpleGraph.dist_self] at hdist; omega
        · rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
          · rw [show i = i0 from Fin.ext hi0]
            exact ((hpart_disj_Xr c.1).mono
              (Finset.subset_union_left.trans Finset.subset_union_left) (hX_sub c v)).symm
          · let j : Fin k := ⟨i.1 - 1, by omega⟩
            have hj_lt : j.1 + 1 < k := by dsimp [j]; omega
            have hdist_le : T_W.dist none (some ⟨c, v⟩) ≤ 1 + (D c).T.dist (D c).r v :=
              attachRootedTrees_dist_none_le
                (fun c' ↦ (D c').T) (fun c' ↦ (D c').r) (fun c' ↦ (D c').isTree) c v
            have hdisj_child := (D c).disjoint_color_of_dist j v (by dsimp [j]; omega)
            have hCj_eq : C_child (part c.1) j = C i ∩ part c.1 := by
              simp only [C_child, hj_lt, ↓reduceDIte]; congr 2; ext; dsimp [j]; omega
            rw [hCj_eq, Finset.disjoint_left] at hdisj_child
            exact Finset.disjoint_left.mpr fun z hzv hzCi ↦
              hdisj_child hzv (Finset.mem_inter.mpr ⟨hzCi, hX_sub c v hzv⟩)
      adj_dist_le := fun {x y} hadj u v hxu hyv ↦ by
        by_cases huv : u = v
        · exact Or.inl huv
        · refine Or.inr ((graphPower_adj_iff_ne_and_dist_le_of_isTree hTW_tree).mpr ⟨huv, ?_⟩)
          have h_edge_none : ∀ (c : ι) (w : (D c).V_T) {a b : V},
              G.Adj a b → a ∈ X_r → b ∈ (D c).X w → T_W.dist none (some ⟨c, w⟩) ≤ k := by
            intro c w a b hab ha hb
            have hb_N : b ∈ N_Xr ∩ part c.1 := Finset.mem_inter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨a, ha, Set.mem_toFinset.mpr hab⟩, hX_sub c w hb⟩
            have hex_j : ∃ j : Fin k, b ∈ C_child (part c.1) j := by
              by_cases hprev : b ∈ prevUnion (part c.1)
              · obtain ⟨p, hp_filt, hbp⟩ := Finset.mem_biUnion.mp hprev
                have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp hp_filt).2
                let j : Fin k := ⟨p.1 - 1, by omega⟩
                have hj_lt : j.1 + 1 < k := by dsimp [j]; omega
                have hp_eq : (⟨j.1 + 1, hj_lt⟩ : Fin k) = p := by ext; dsimp [j]; omega
                exact ⟨j, by simpa only [C_child, hj_lt, ↓reduceDIte, hp_eq] using hbp⟩
              · have hnlt : ¬ ((k - 1) + 1 < k) := by omega
                refine ⟨⟨k - 1, by omega⟩, ?_⟩; simp only [C_child, hnlt, ↓reduceDIte]
                exact Finset.mem_sdiff.mpr ⟨hb_N, hprev⟩
            obtain ⟨j, hbj⟩ := hex_j
            have hdist_w : (D c).T.dist (D c).r w ≤ j.1 := by
              by_contra hgt
              exact Finset.not_disjoint_iff.mpr ⟨b, hb, hbj⟩
                ((D c).disjoint_color_of_dist j w (by omega))
            have hle_none : T_W.dist none (some ⟨c, w⟩) ≤ 1 + (D c).T.dist (D c).r w :=
              attachRootedTrees_dist_none_le
                (fun c' ↦ (D c').T) (fun c' ↦ (D c').r) (fun c' ↦ (D c').isTree) c w
            omega
          rcases u with _ | ⟨c₁, w₁⟩ <;> rcases v with _ | ⟨c₂, w₂⟩
          · exact False.elim (huv rfl)
          · exact h_edge_none c₂ w₂ hadj hxu hyv
          · rw [SimpleGraph.dist_comm]; exact h_edge_none c₁ w₁ hadj.symm hyv hxu
          · by_cases hc : c₁ = c₂
            · subst hc
              rcases (D c₁).adj_dist_le hadj w₁ w₂ hxu hyv with rfl | hpow
              · exact False.elim (huv rfl)
              · exact (iso_dist_le
                  (attachChildHom (fun c' ↦ (D c').T) (fun c' ↦ (D c').r) c₁)
                  w₁ w₂ (D c₁).isTree.connected).trans
                  ((graphPower_adj_iff_ne_and_dist_le_of_isTree (D c₁).isTree).mp hpow).2
            · exfalso
              have hx_p1 := hX_sub c₁ w₁ hxu; have hy_p2 := hX_sub c₂ w₂ hyv
              rcases c₁ with ⟨_ | _, _⟩ <;> rcases c₂ with ⟨_ | _, _⟩ <;>
                first | exact hc (Subtype.ext rfl)
                      | exact hAB_noadj x (Finset.sdiff_subset hx_p1) y
                          (Finset.sdiff_subset hy_p2) hadj
                      | exact hAB_noadj y (Finset.sdiff_subset hy_p2) x
                          (Finset.sdiff_subset hx_p1) hadj.symm }⟩

/-- **Binary-tree vertex partition into a bounded tree power** under an induced-subgraph treewidth
bound: for any nonempty finite graph `G` with vertex degrees at most `Δ` and induced subgraphs of
size `x` having treewidth at most `t(x)`, setting `k := treePowerStepParam Δ` and
`s := treePowerSepParam Δ |V| t` produces a binary tree `T` on `m ≤ |V| / s + 1` vertices and a
partition `X : Fin m → Finset V` of `V` into nonempty parts of size `#(X u) ≤ 2 * s`, with
`#(X u) = 2 * s` on every non-leaf (`2 ≤ (T.neighborSet u).ncard`), such that adjacent vertices of
`G` lie in equal or `(graphPower T k)`-adjacent parts. -/
theorem exists_binary_tree_partition_power_of_induce
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    let k := treePowerStepParam Δ
    let s := treePowerSepParam Δ (Fintype.card V) t
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (X : Fin m → Finset V),
      1 ≤ m ∧ m ≤ Fintype.card V / s + 1 ∧ T.IsTree ∧
      (T.neighborSet r).ncard ≤ 2 ∧ (∀ u : Fin m, (T.neighborSet u).ncard ≤ 3) ∧
      (∀ u : Fin m, (X u).Nonempty) ∧ Pairwise (Disjoint on X) ∧
      Finset.univ.biUnion X = Finset.univ ∧ (∀ u : Fin m, #(X u) ≤ 2 * s) ∧
      (∀ u : Fin m, 2 ≤ (T.neighborSet u).ncard → #(X u) = 2 * s) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∀ u v : Fin m,
        x ∈ X u → y ∈ X v → u = v ∨ (graphPower T k).Adj u v) := by
  classical
  let s := treePowerSepParam Δ (Fintype.card V) t
  have hs_pos : 1 ≤ s := one_le_treePowerSepParam Fintype.card_pos ht_nonneg
  obtain ⟨D⟩ := exists_treePowerDecomp G hdeg ht_nonneg ht_mono htw
    (Fintype.card V) Finset.univ Finset.card_univ Fintype.card_pos (fun _ ↦ ∅)
    (fun _ _ _ ↦ Finset.disjoint_empty_left _) (fun _ ↦ Finset.empty_subset _) (fun _ ↦ by simp)
  let _ := D.fintype_VT; let _ := D.decEq_VT
  let m := Fintype.card D.V_T; let e : D.V_T ≃ Fin m := Fintype.equivFin D.V_T
  let T : SimpleGraph (Fin m) := D.T.comap e.symm
  let iso : T ≃g D.T := ⟨e.symm, fun {_ _} ↦ Iff.rfl⟩
  let I_set := Finset.univ.filter fun u : D.V_T ↦ D.isInternal u = true
  have hI_bound : (2 * s) * #I_set ≤ Fintype.card V := by
    calc (2 * s) * #I_set = ∑ _u ∈ I_set, 2 * s := by simp [mul_comm]
      _ = ∑ u ∈ I_set, #(D.X u) :=
        Finset.sum_congr rfl fun u hu ↦ (D.card_X_internal u (Finset.mem_filter.mp hu).2).symm
      _ ≤ ∑ u : D.V_T, #(D.X u) := Finset.sum_le_sum_of_subset (Finset.subset_univ I_set)
      _ = Fintype.card V := by
        rw [← Finset.card_biUnion (fun _ _ _ _ huv ↦ D.disjoint_X huv), D.biUnion_X,
          Finset.card_univ]
  have h2I : 2 * #I_set ≤ Fintype.card V / s := (Nat.le_div_iff_mul_le hs_pos).mpr (by linarith)
  have hm_le : m ≤ Fintype.card V / s + 1 := by
    have hcard := D.card_le_internal
    have hI_eq : #(Finset.univ.filter fun u : D.V_T ↦ D.isInternal u = true) = #I_set := by
      convert rfl
    rw [hI_eq] at hcard; exact hcard.trans (by omega)
  have hT_tree : T.IsTree := iso.isTree_iff.mpr D.isTree
  refine ⟨m, T, e D.r, fun u ↦ D.X (e.symm u), Fintype.card_pos_iff.mpr ⟨D.r⟩, hm_le, hT_tree,
    by rw [iso_ncard_neighborSet iso (e D.r)]
       change (D.T.neighborSet (e.symm (e D.r))).ncard ≤ 2; rw [e.symm_apply_apply]; exact D.deg_r,
    fun u ↦ by rw [iso_ncard_neighborSet iso u]; exact D.deg_le (e.symm u),
    fun u ↦ D.nonempty_X (e.symm u), fun u₁ u₂ hne ↦ D.disjoint_X (e.symm.injective.ne hne),
    by convert D.biUnion_X using 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
       exact ⟨fun ⟨u, hu⟩ ↦ ⟨e.symm u, hu⟩, fun ⟨w, hw⟩ ↦ ⟨e w, by simpa using hw⟩⟩,
    fun u ↦ D.card_X_le (e.symm u), fun u hdeg2 ↦ ?_, fun {x y} hadj u v hxu hyv ↦ ?_⟩
  · cases h_int : D.isInternal (e.symm u)
    · exfalso; rw [iso_ncard_neighborSet iso u] at hdeg2
      have hle := D.leaf_ncard (e.symm u) h_int
      have hle' : (D.T.neighborSet (e.symm u)).ncard ≤ 1 := hle.trans (by split_ifs <;> omega)
      change (D.T.neighborSet (e.symm u)).ncard ≥ 2 at hdeg2; omega
    · exact D.card_X_internal (e.symm u) h_int
  · by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ((graphPower_adj_iff_ne_and_dist_le_of_isTree hT_tree).mpr ⟨huv, ?_⟩)
      rcases D.adj_dist_le hadj (e.symm u) (e.symm v) hxu hyv with heq | hpow
      · exact False.elim (huv (e.symm.injective heq))
      · rw [iso_dist_eq iso hT_tree.connected]
        exact ((graphPower_adj_iff_ne_and_dist_le_of_isTree D.isTree).mp hpow).2

/-- **Binary-tree vertex partition into a bounded tree power** under a general subgraph treewidth
bound (`G.maxDegree ≤ Δ`). -/
theorem exists_binary_tree_partition_power
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ (U : Finset V) (H : SimpleGraph U),
      (∀ a b : U, H.Adj a b → G.Adj a.1 b.1) → 1 ≤ #U → (H.treewidth : ℝ) ≤ t (#U : ℝ)) :
    let k := treePowerStepParam Δ
    let s := treePowerSepParam Δ (Fintype.card V) t
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (r : Fin m) (X : Fin m → Finset V),
      1 ≤ m ∧ m ≤ Fintype.card V / s + 1 ∧ T.IsTree ∧
      (T.neighborSet r).ncard ≤ 2 ∧ (∀ u : Fin m, (T.neighborSet u).ncard ≤ 3) ∧
      (∀ u : Fin m, (X u).Nonempty) ∧ Pairwise (Disjoint on X) ∧
      Finset.univ.biUnion X = Finset.univ ∧ (∀ u : Fin m, #(X u) ≤ 2 * s) ∧
      (∀ u : Fin m, 2 ≤ (T.neighborSet u).ncard → #(X u) = 2 * s) ∧
      (∀ ⦃x y : V⦄, G.Adj x y → ∀ u v : Fin m,
        x ∈ X u → y ∈ X v → u = v ∨ (graphPower T k).Adj u v) := by
  have hdeg_ncard : ∀ v : V, (G.neighborSet v).ncard ≤ Δ := fun v ↦ by
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]; exact (G.degree_le_maxDegree v).trans hdeg
  exact exists_binary_tree_partition_power_of_induce G hdeg_ncard ht_nonneg ht_mono
    fun U hU ↦ htw U (G.induce (U : Set V)) (fun _ _ h ↦ h) hU

/-! ### 3. Binary-tree power strong-product embedding -/

private lemma dist_treeParent_eq_sub_one {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r x : Fin m) : T.dist r (hT.treeParent r x) = T.dist r x - 1 := by
  by_cases hx : x = r
  · subst hx; rw [hT.treeParent_root, SimpleGraph.dist_self]
  · have h := hT.vertexLength_treeParent_add_one (o := r) hx
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h; omega

private lemma dist_iterate_treeParent {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r : Fin m) (t : ℕ) (x : Fin m) : T.dist r ((hT.treeParent r)^[t] x) = T.dist r x - t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', dist_treeParent_eq_sub_one, ih]; omega

private lemma isAncestor_iterate_treeParent {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r : Fin m) (t : ℕ) (x : Fin m) : hT.IsAncestor r ((hT.treeParent r)^[t] x) x := by
  induction t with
  | zero => exact hT.isAncestor_refl r x
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : (hT.treeParent r)^[t] x = r
    · rw [h, hT.treeParent_root]; exact hT.isAncestor_root r x
    · exact hT.isAncestor_trans (hT.treeParent_isAncestor h) ih

private lemma iterate_treeParent_eq_of_isAncestor {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) {r u x : Fin m} (hux : hT.IsAncestor r u x) :
    (hT.treeParent r)^[T.dist r x - T.dist r u] x = u := by
  have hle : T.dist r u ≤ T.dist r x := by
    simpa only [SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hux
  generalize hd : T.dist r x - T.dist r u = d
  induction d generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]; by_contra hne
    have hlt : T.dist r u < T.dist r x := by
      simpa only [SimpleGraph.vertexLength_def] using
        hT.vertexLength_lt_of_isAncestor_ne hux (Ne.symm hne)
    omega
  | succ d ih =>
    have hne_ux : u ≠ x := by rintro rfl; omega
    have hx_ne_r : x ≠ r := by rintro rfl; simp at hd
    have hux' : hT.IsAncestor r u (hT.treeParent r x) :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne_r).mp hux).resolve_left hne_ux
    have hle' : T.dist r u ≤ T.dist r (hT.treeParent r x) := by
      simpa only [SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hux'
    have hd' : T.dist r (hT.treeParent r x) - T.dist r u = d := by
      have := dist_treeParent_eq_sub_one hT r x; omega
    rw [Function.iterate_succ_apply]; exact ih hux' hle' hd'

private lemma isAncestor_of_isAncestor_common {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) {r u v x : Fin m} (hux : hT.IsAncestor r u x) (hvx : hT.IsAncestor r v x)
    (hduv : T.dist r u ≤ T.dist r v) : hT.IsAncestor r u v := by
  have hvle : T.dist r v ≤ T.dist r x := by
    simpa only [SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hvx
  have hu_eq := iterate_treeParent_eq_of_isAncestor hT hux
  have hv_eq := iterate_treeParent_eq_of_isAncestor hT hvx
  have hadd : T.dist r x - T.dist r u =
      (T.dist r v - T.dist r u) + (T.dist r x - T.dist r v) := by omega
  rw [← hu_eq, hadd, Function.iterate_add_apply, hv_eq]
  exact isAncestor_iterate_treeParent hT r _ v

private lemma isAncestor_of_walk_min_dist {m : ℕ} {T : SimpleGraph (Fin m)}
    (hT : T.IsTree) {r z w : Fin m} (Q : T.Walk z w)
    (hmin : ∀ v ∈ Q.support, T.dist r w ≤ T.dist r v) : hT.IsAncestor r w z := by
  induction Q with
  | nil => exact hT.isAncestor_refl r _
  | @cons a b w hadj Q' ih =>
    have hw_b : hT.IsAncestor r w b := ih fun v hv ↦
      hmin v (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hv)
    have hmin_a : T.dist r w ≤ T.dist r a := hmin a (SimpleGraph.Walk.start_mem_support _)
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
    · exact isAncestor_of_isAncestor_common hT hw_b hab.isAncestor hmin_a
    · exact hT.isAncestor_trans hw_b hba.isAncestor

private lemma sum_range_two_pow_add_one (L : ℕ) : (∑ d ∈ Finset.range L, 2 ^ d) + 1 = 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma ncard_levelDesc_le_two_pow {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r : Fin m) (hdeg_r : (T.neighborSet r).ncard ≤ 2)
    (hdeg : ∀ u : Fin m, (T.neighborSet u).ncard ≤ 3) (u : Fin m) (d : ℕ) :
    {w : Fin m | hT.IsAncestor r u w ∧ T.dist r w = T.dist r u + d}.ncard ≤ 2 ^ d := by
  classical
  have hchild_le : ∀ z : Fin m, #(hT.childrenFinset r z) ≤ 2 := fun z ↦ by
    by_cases hz : z = r
    · rw [hz]; have hnc := Set.ncard_coe_finset (hT.childrenFinset r r)
      rw [hT.coe_childrenFinset] at hnc
      exact hnc.symm.trans_le
        ((Set.ncard_le_ncard (hT.children_subset_neighborSet r r)).trans hdeg_r)
    · have hp_mem : hT.treeParent r z ∈ T.neighborSet z := (hT.adj_treeParent hz).symm
      have hp_not : hT.treeParent r z ∉ hT.children r z := fun hc ↦ by
        have h1 := (hT.mem_children_iff.mp hc).vertexLength_eq
        have h2 := hT.vertexLength_treeParent_add_one (o := r) hz; omega
      have hnc := Set.ncard_le_ncard
        (Set.insert_subset hp_mem (hT.children_subset_neighborSet r z)) (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hp_not (Set.toFinite _), ← hT.coe_childrenFinset,
        Set.ncard_coe_finset] at hnc
      have := hdeg z; omega
  let levelDesc : ℕ → Finset (Fin m) := fun j ↦
    Finset.univ.filter (fun w : Fin m ↦ hT.IsAncestor r u w ∧ T.dist r w = T.dist r u + j)
  have hcoe : (levelDesc d : Set (Fin m)) =
      {w : Fin m | hT.IsAncestor r u w ∧ T.dist r w = T.dist r u + d} := by ext w; simp [levelDesc]
  rw [← hcoe, Set.ncard_coe_finset]; clear hcoe
  induction d with
  | zero =>
    have hsub : levelDesc 0 ⊆ {u} := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨_, hanc, hdist⟩
      have heq := iterate_treeParent_eq_of_isAncestor hT hanc
      rw [show T.dist r w - T.dist r u = 0 by omega, Function.iterate_zero, id_eq] at heq
      exact Finset.mem_singleton.mpr heq
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    have hsub : levelDesc (d + 1) ⊆ (levelDesc d).biUnion (fun z ↦ hT.childrenFinset r z) := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hanc, hdist⟩
      have hw_ne_r : w ≠ r := by rintro rfl; simp at hdist
      have hu_ne_w : u ≠ w := by rintro rfl; omega
      have hanc_p : hT.IsAncestor r u (hT.treeParent r w) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hw_ne_r).mp hanc).resolve_left hu_ne_w
      have hdist_p : T.dist r (hT.treeParent r w) = T.dist r u + d := by
        have := dist_treeParent_eq_sub_one hT r w; omega
      exact Finset.mem_biUnion.mpr ⟨hT.treeParent r w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc_p, hdist_p⟩,
        (hT.mem_childrenFinset_iff (o := r)).mpr (hT.isChild_treeParent hw_ne_r)⟩
    calc #(levelDesc (d + 1)) ≤ ∑ z ∈ levelDesc d, #(hT.childrenFinset r z) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ levelDesc d, 2 := Finset.sum_le_sum fun z _ ↦ hchild_le z
      _ = #(levelDesc d) * 2 := by simp
      _ ≤ 2 ^ d * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (d + 1) := (pow_succ 2 d).symm

/-- **Strong-product embedding of powers of rooted binary trees**: for any rooted binary tree `T`
on `Fin m` (`(T.neighborSet r).ncard ≤ 2` and `∀ u, (T.neighborSet u).ncard ≤ 3`) and any `1 ≤ k`,
there exist `1 ≤ m' ≤ m` and a tree `T'` on `Fin m'` of maximum degree at most `1 + 2 ^ k` such
that `graphPower T k` embeds as a subgraph into
`T' ⊠ SimpleGraph.completeGraph (Fin (2 ^ (k / 2 + 1) * 2 ^ k))`. -/
theorem exists_tree_strongProd_of_graphPower_binary_tree
    {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r : Fin m)
    (hdeg_r : (T.neighborSet r).ncard ≤ 2)
    (hdeg : ∀ u : Fin m, (T.neighborSet u).ncard ≤ 3) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (m' : ℕ) (T' : SimpleGraph (Fin m')) (_ : DecidableRel T'.Adj),
      1 ≤ m' ∧ m' ≤ m ∧ T'.IsTree ∧ T'.maxDegree ≤ 1 + 2 ^ k ∧
      (∀ u : Fin m', T'.degree u ≤ 1 + 2 ^ k) ∧
      (∀ u : Fin m', (T'.neighborSet u).ncard ≤ 1 + 2 ^ k) ∧
      graphPower T k ⊑ T' ⊠ SimpleGraph.completeGraph (Fin (2 ^ (k / 2 + 1) * 2 ^ k)) := by
  classical
  let p : Fin m → Fin m := hT.treeParent r; let depth : Fin m → ℕ := T.dist r
  let f : Fin m → Fin m := p^[k / 2]; let U : Finset (Fin m) := Finset.univ.image f
  have hr_U : r ∈ U := Finset.mem_image.mpr
    ⟨r, Finset.mem_univ r, Function.iterate_fixed (hT.treeParent_root r) (k / 2)⟩
  have hU_closed : ∀ u ∈ U, ∀ t : ℕ, p^[t] u ∈ U := fun u hu t ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    refine Finset.mem_image.mpr ⟨p^[t] x, Finset.mem_univ _, ?_⟩
    dsimp only [f]; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  have hlev_card : ∀ (u : Fin m) (d : ℕ),
      #(Finset.univ.filter (fun w : Fin m ↦
        hT.IsAncestor r u w ∧ depth w = depth u + d)) ≤ 2 ^ d := fun u d ↦ by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun w hw ↦ by simpa [depth] using hw)).trans
      (ncard_levelDesc_le_two_pow hT r hdeg_r hdeg u d)
  have hball_le : ∀ (u : Fin m) (L : ℕ),
      #(Finset.univ.filter (fun w : Fin m ↦
        hT.IsAncestor r u w ∧ depth w < depth u + L)) ≤ 2 ^ L := fun u L ↦ by
    let levelDesc : ℕ → Finset (Fin m) := fun d ↦
      Finset.univ.filter (fun w : Fin m ↦ hT.IsAncestor r u w ∧ depth w = depth u + d)
    have hsub : Finset.univ.filter (fun w : Fin m ↦
        hT.IsAncestor r u w ∧ depth w < depth u + L) ⊆ (Finset.range L).biUnion levelDesc := by
      intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, hanc, hlt⟩
      have hle : depth u ≤ depth w := by
        simpa only [depth, SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hanc
      exact Finset.mem_biUnion.mpr ⟨depth w - depth u, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc, by omega⟩⟩
    calc #(Finset.univ.filter (fun w : Fin m ↦ hT.IsAncestor r u w ∧ depth w < depth u + L))
        ≤ ∑ d ∈ Finset.range L, #(levelDesc d) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.range L, 2 ^ d := Finset.sum_le_sum fun d _ ↦ hlev_card u d
      _ ≤ 2 ^ L := by have := sum_range_two_pow_add_one L; omega
  have hfiber_f : ∀ u : Fin m, #(Finset.univ.filter (fun x : Fin m ↦ f x = u)) ≤
      2 ^ (k / 2 + 1) := fun u ↦ by
    refine (Finset.card_le_card fun x hx ↦ ?_).trans (hball_le u (k / 2 + 1))
    have hfx : p^[k / 2] x = u := (Finset.mem_filter.mp hx).2
    have hanc : hT.IsAncestor r u x := hfx ▸ isAncestor_iterate_treeParent hT r (k / 2) x
    have hdu : depth u = depth x - k / 2 := hfx ▸ dist_iterate_treeParent hT r (k / 2) x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc, by omega⟩
  have hf_anc_dist : ∀ x y : Fin m, T.dist x y ≤ k →
      (hT.IsAncestor r (f x) (f y) ∨ hT.IsAncestor r (f y) (f x)) ∧
        T.dist (f x) (f y) ≤ k := fun x y hdxy ↦ by
    let P := hT.uniquePath x y
    obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image P.support.toFinset depth
      ⟨x, List.mem_toFinset.mpr P.start_mem_support⟩
    have hw_supp : w ∈ P.support := List.mem_toFinset.mp hw_mem
    have hmin_supp : ∀ v ∈ P.support, depth w ≤ depth v :=
      fun v hv ↦ hw_min v (List.mem_toFinset.mpr hv)
    have hwx : hT.IsAncestor r w x := isAncestor_of_walk_min_dist hT (P.takeUntil w hw_supp)
      fun v hv ↦ hmin_supp v (P.support_takeUntil_subset_support hw_supp hv)
    have hwy : hT.IsAncestor r w y := isAncestor_of_walk_min_dist hT
      (P.dropUntil w hw_supp).reverse fun v hv ↦ hmin_supp v
        (P.support_dropUntil_subset_support hw_supp
          (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse _ ▸ hv)))
    have hdist_wx : T.dist w x = depth x - depth w := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hwx; dsimp only [depth] at *; omega
    have hdist_wy : T.dist w y = depth y - depth w := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hwy; dsimp only [depth] at *; omega
    have hsum_xy := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_supp
    rw [@SimpleGraph.dist_comm _ T x w, hdist_wx, hdist_wy] at hsum_xy
    have hhalf_step : ∀ a b : Fin m, hT.IsAncestor r w a → hT.IsAncestor r w b →
        depth a - depth w ≤ k / 2 → (depth a - depth w) + (depth b - depth w) ≤ k →
        (hT.IsAncestor r (f a) (f b) ∨ hT.IsAncestor r (f b) (f a)) ∧
          T.dist (f a) (f b) ≤ k := fun a b hwa hwb ha_half hab_k ↦ by
      have hdwa : depth w ≤ depth a := by
        simpa only [depth, SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hwa
      have hdwb : depth w ≤ depth b := by
        simpa only [depth, SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor hwb
      have hw_eq : p^[depth a - depth w] a = w := iterate_treeParent_eq_of_isAncestor hT hwa
      have hfa_eq : f a = p^[k / 2 - (depth a - depth w)] w := by
        have hk_split : k / 2 = (k / 2 - (depth a - depth w)) + (depth a - depth w) := by omega
        calc f a = p^[(k / 2 - (depth a - depth w)) + (depth a - depth w)] a :=
              congrArg (fun t ↦ p^[t] a) hk_split
          _ = p^[k / 2 - (depth a - depth w)] w := by rw [Function.iterate_add_apply, hw_eq]
      have hfa_b : hT.IsAncestor r (f a) b :=
        hfa_eq ▸ hT.isAncestor_trans (isAncestor_iterate_treeParent hT r _ w) hwb
      have hfb_b : hT.IsAncestor r (f b) b := isAncestor_iterate_treeParent hT r (k / 2) b
      have hfa_d : depth (f a) = depth a - k / 2 := dist_iterate_treeParent hT r (k / 2) a
      have hfb_d : depth (f b) = depth b - k / 2 := dist_iterate_treeParent hT r (k / 2) b
      rcases le_total (depth (f a)) (depth (f b)) with hle | hle
      · have hanc := isAncestor_of_isAncestor_common hT hfa_b hfb_b hle
        have hd_eq := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
        exact ⟨Or.inl hanc, by dsimp only [depth] at *; omega⟩
      · have hanc := isAncestor_of_isAncestor_common hT hfb_b hfa_b hle
        have hd_eq := hT.isAncestor_iff_dist_add_dist_eq.mp hanc
        rw [@SimpleGraph.dist_comm _ T (f b) (f a)] at hd_eq
        exact ⟨Or.inr hanc, by dsimp only [depth] at *; omega⟩
    by_cases hx_half : depth x - depth w ≤ k / 2
    · exact hhalf_step x y hwx hwy hx_half (hsum_xy.trans_le hdxy)
    · rcases hhalf_step y x hwy hwx (by omega) (by omega) with ⟨hanc_yx, hdist_yx⟩
      exact ⟨hanc_yx.symm, by rwa [@SimpleGraph.dist_comm _ T]⟩
  let R_blk : Finset (Fin m) := U.filter (fun u ↦ k ∣ depth u)
  have hr_R : r ∈ R_blk := Finset.mem_filter.mpr ⟨hr_U, by simp [depth]⟩
  let _ : Nonempty ↥(R_blk : Set (Fin m)) := ⟨⟨r, hr_R⟩⟩
  let ρ : Fin m → Fin m := fun u ↦ p^[depth u % k] u
  have hρ_mem : ∀ u ∈ U, ρ u ∈ R_blk := fun u hu ↦ by
    refine Finset.mem_filter.mpr ⟨hU_closed u hu _, ?_⟩
    have hd_ρ : depth (ρ u) = depth u - depth u % k := dist_iterate_treeParent hT r _ u
    have hdiv := Nat.div_add_mod (depth u) k; exact ⟨depth u / k, by omega⟩
  let P_blk : Fin m → Fin m := p^[k]
  have hP_mem : ∀ v ∈ R_blk, P_blk v ∈ R_blk := fun v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hvU, q, hq⟩
    refine Finset.mem_filter.mpr ⟨hU_closed v hvU k, ?_⟩
    have hd_P : depth (P_blk v) = depth v - k := dist_iterate_treeParent hT r k v
    rcases q with _ | q'
    · exact ⟨0, by omega⟩
    · rw [Nat.mul_succ] at hq; exact ⟨q', by omega⟩
  have hP_depth : ∀ v ∈ R_blk, v ≠ r → depth (P_blk v) + k = depth v := fun v hv hne ↦ by
    rcases Finset.mem_filter.mp hv with ⟨_, q, hq⟩
    have hd_pos : 0 < depth v := by
      simpa only [depth, SimpleGraph.vertexLength_def] using hT.vertexLength_pos_of_ne hne
    have hq_pos : 1 ≤ q := by rcases q with _ | q' <;> [(simp only [mul_zero] at hq; omega); omega]
    have hk_le : k ≤ depth v := calc k = k * 1 := (mul_one k).symm
      _ ≤ k * q := Nat.mul_le_mul_left k hq_pos
      _ = depth v := hq.symm
    have hd_P : depth (P_blk v) = depth v - k := dist_iterate_treeParent hT r k v; omega
  let G_blk : SimpleGraph ↥(R_blk : Set (Fin m)) :=
    { Adj := fun a b ↦ (a.1 ≠ r ∧ P_blk a.1 = b.1) ∨ (b.1 ≠ r ∧ P_blk b.1 = a.1)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
          { have := hP_depth a.1 a.2 hne; rw [heq] at this; omega }⟩ }
  have hG_blk_tree : G_blk.IsTree := by
    have hreach : ∀ (d : ℕ) (a : ↥(R_blk : Set (Fin m))),
        depth a.1 = d → G_blk.Reachable ⟨r, hr_R⟩ a := fun d ↦
      Nat.strongRecOn d fun d ih a had ↦ by
        by_cases ha : a.1 = r
        · exact (Subtype.ext ha : a = ⟨r, hr_R⟩) ▸ SimpleGraph.Reachable.refl _
        · let b : ↥(R_blk : Set (Fin m)) := ⟨P_blk a.1, hP_mem a.1 a.2⟩
          have hstep := hP_depth a.1 a.2 ha
          have hadj : G_blk.Adj b a := Or.inr ⟨ha, rfl⟩
          exact (ih (depth b.1) (by dsimp [b]; omega) b rfl).trans hadj.reachable
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk fun a b ↦ (hreach _ a rfl).symm.trans (hreach _ b rfl), ?_⟩
    let S_nr := {a : ↥(R_blk : Set (Fin m)) // a.1 ≠ r}
    let φ : S_nr → G_blk.edgeSet := fun ⟨a, ha⟩ ↦
      ⟨s(a, ⟨P_blk a.1, hP_mem a.1 a.2⟩), Or.inl ⟨ha, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso; have hd1 := hP_depth a₁.1 a₁.2 ha₁; have hd2 := hP_depth a₂.1 a₂.2 ha₂
          have heq1 : a₁.1 = P_blk a₂.1 := congrArg Subtype.val h1
          have heq2 : P_blk a₁.1 = a₂.1 := congrArg Subtype.val h2
          rw [heq2] at hd1; rw [← heq1] at hd2; omega
      · revert he; refine Sym2.ind (fun x y he ↦ ?_) e
        rcases he with ⟨hx, hy_eq⟩ | ⟨hy, hx_eq⟩
        · exact ⟨⟨x, hx⟩, Subtype.ext (congrArg (s(x, ·)) (Subtype.ext hy_eq))⟩
        · exact ⟨⟨y, hy⟩, Subtype.ext ((congrArg (s(y, ·)) (Subtype.ext hx_eq)).trans Sym2.eq_swap)⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    have hcard_R : Fintype.card ↥(R_blk : Set (Fin m)) = #R_blk := Fintype.card_coe R_blk
    have hcard_nr : Fintype.card S_nr = #(R_blk.erase r) := by
      rw [← Fintype.card_coe (R_blk.erase r)]
      exact Fintype.card_congr
        { toFun := fun ⟨a, ha⟩ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, Finset.erase_subset r R_blk hv⟩, (Finset.mem_erase.mp hv).1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hcard_R, hcard_nr, Finset.card_erase_add_one hr_R]
  have hG_blk_deg : ∀ b : ↥(R_blk : Set (Fin m)),
      (G_blk.neighborSet b).ncard ≤ 1 + 2 ^ k := fun b ↦ by
    let levelK := Finset.univ.filter
      (fun w : Fin m ↦ hT.IsAncestor r b.1 w ∧ depth w = depth b.1 + k)
    let parSet : Finset (Fin m) := if b.1 = r then ∅ else {P_blk b.1}
    have hsub : Subtype.val '' G_blk.neighborSet b ⊆ (parSet ∪ levelK : Set (Fin m)) := by
      rintro w ⟨a, ha, rfl⟩; simp only [Set.mem_union, Finset.mem_coe]
      rcases ha with ⟨hb_ne, hPb⟩ | ⟨ha_ne, hPa⟩
      · exact Or.inl (by simp [parSet, hb_ne, hPb])
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hPa ▸ isAncestor_iterate_treeParent hT r k a.1, ?_⟩)
        have := hP_depth a.1 a.2 ha_ne; rw [hPa] at this; omega
    have hle1 := (Set.ncard_image_of_injective (G_blk.neighborSet b)
      Subtype.val_injective).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [← Finset.coe_union, Set.ncard_coe_finset] at hle1
    have hpar_le : #parSet ≤ 1 := by dsimp only [parSet]; split_ifs <;> simp
    have hlev_le : #levelK ≤ 2 ^ k := hlev_card b.1 k
    have hunion := Finset.card_union_le parSet levelK; omega
  have hρ_adj : ∀ {u v : Fin m} (hu : u ∈ U) (hv : v ∈ U), hT.IsAncestor r u v → T.dist u v ≤ k →
      ρ u = ρ v ∨ G_blk.Adj ⟨ρ u, hρ_mem u hu⟩ ⟨ρ v, hρ_mem v hv⟩ := by
    intro u v hu hv huv hduv
    have hd_le : depth u ≤ depth v := by
      simpa only [depth, SimpleGraph.vertexLength_def] using hT.vertexLength_le_of_isAncestor huv
    have hdist_uv : T.dist u v = depth v - depth u := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp huv; dsimp only [depth] at *; omega
    have hq_le1 : depth u / k ≤ depth v / k := Nat.div_le_div_right hd_le
    have hq_le2 : depth v / k ≤ depth u / k + 1 :=
      (Nat.div_le_div_right (by omega : depth v ≤ depth u + k)).trans
        (Nat.add_div_right (depth u) hk).le
    have hu_eq : p^[depth v - depth u] v = u := iterate_treeParent_eq_of_isAncestor hT huv
    have hρu_eq : ρ u = p^[depth u % k + (depth v - depth u)] v := by
      dsimp only [ρ]; rw [Function.iterate_add_apply, hu_eq]
    have hdiv_u := Nat.div_add_mod (depth u) k; have hdiv_v := Nat.div_add_mod (depth v) k
    rcases (by omega : depth v / k = depth u / k ∨ depth v / k = depth u / k + 1) with
      hq_eq | hq_succ
    · left; rw [hρu_eq, show depth u % k + (depth v - depth u) = depth v % k by
        rw [hq_eq] at hdiv_v; omega]
    · right; refine Or.inr ?_; change ρ v ≠ r ∧ P_blk (ρ v) = ρ u
      refine ⟨fun hρv_r ↦ ?_, ?_⟩
      · have hd_ρv : depth (ρ v) = depth v - depth v % k := dist_iterate_treeParent hT r _ v
        have hdr : depth r = 0 := SimpleGraph.dist_self
        have := Nat.zero_le (k * (depth u / k))
        rw [hρv_r, hdr] at hd_ρv; rw [hq_succ, Nat.mul_add, mul_one] at hdiv_v; omega
      · rw [hρu_eq, show depth u % k + (depth v - depth u) = k + depth v % k by
          rw [hq_succ, Nat.mul_add, mul_one] at hdiv_v; omega, Function.iterate_add_apply]
  let m' : ℕ := #R_blk; have hm'_pos : 1 ≤ m' := Finset.card_pos.mpr ⟨r, hr_R⟩
  have hm'_le : m' ≤ m := (Finset.card_le_univ R_blk).trans (by simp)
  let e' : ↥(R_blk : Set (Fin m)) ≃ Fin m' :=
    (Fintype.equivFin ↥(R_blk : Set (Fin m))).trans (finCongr (Fintype.card_coe R_blk))
  let T' : SimpleGraph (Fin m') := G_blk.comap e'.symm
  let iso_blk : T' ≃g G_blk := ⟨e'.symm, fun {_ _} ↦ Iff.rfl⟩
  have hT'_tree : T'.IsTree := iso_blk.isTree_iff.mpr hG_blk_tree
  have hT'_ncard : ∀ u : Fin m', (T'.neighborSet u).ncard ≤ 1 + 2 ^ k := fun u ↦ by
    rw [iso_ncard_neighborSet iso_blk u]; exact hG_blk_deg (e'.symm u)
  have hT'_deg : ∀ u : Fin m', T'.degree u ≤ 1 + 2 ^ k := fun u ↦ by
    have h := Set.ncard_coe_finset (T'.neighborFinset u)
    rw [T'.coe_neighborFinset u] at h; exact h.symm.trans_le (hT'_ncard u)
  have hT'_max : T'.maxDegree ≤ 1 + 2 ^ k := T'.maxDegree_le_of_forall_degree_le (1 + 2 ^ k) hT'_deg
  let π : Fin m → Fin m' :=
    fun x ↦ e' ⟨ρ (f x), hρ_mem (f x) (Finset.mem_image_of_mem f (Finset.mem_univ x))⟩
  have hπ_fiber : ∀ w : Fin m', #(Finset.univ.filter (fun x : Fin m ↦ π x = w)) ≤
      2 ^ (k / 2 + 1) * 2 ^ k := fun w ↦ by
    let b := e'.symm w; let B_b := U.filter (fun u ↦ ρ u = b.1)
    have hBb_card : #B_b ≤ 2 ^ k := by
      refine (Finset.card_le_card fun u hu ↦ ?_).trans (hball_le b.1 k)
      rcases Finset.mem_filter.mp hu with ⟨_, hρu⟩
      have hanc : hT.IsAncestor r b.1 u := hρu ▸ isAncestor_iterate_treeParent hT r _ u
      have hdb : depth b.1 = depth u - depth u % k := hρu ▸ dist_iterate_treeParent hT r _ u
      have := Nat.mod_lt (depth u) hk; have := Nat.mod_le (depth u) k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc, by omega⟩
    have hsub_π : Finset.univ.filter (fun x : Fin m ↦ π x = w) ⊆
        B_b.biUnion (fun u ↦ Finset.univ.filter (fun x : Fin m ↦ f x = u)) := fun x hx ↦ by
      have hρfx : ρ (f x) = b.1 := by
        simpa [π, b] using congrArg (fun z ↦ (e'.symm z).1) (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨f x,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ x), hρfx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    calc #(Finset.univ.filter (fun x : Fin m ↦ π x = w))
        ≤ ∑ u ∈ B_b, #(Finset.univ.filter (fun x : Fin m ↦ f x = u)) :=
          (Finset.card_le_card hsub_π).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ B_b, 2 ^ (k / 2 + 1) := Finset.sum_le_sum fun u _ ↦ hfiber_f u
      _ = #B_b * 2 ^ (k / 2 + 1) := by simp
      _ ≤ 2 ^ k * 2 ^ (k / 2 + 1) := Nat.mul_le_mul_right _ hBb_card
      _ = 2 ^ (k / 2 + 1) * 2 ^ k := mul_comm _ _
  have hπ_adj : ∀ ⦃x y : Fin m⦄, (graphPower T k).Adj x y →
      π x = π y ∨ T'.Adj (π x) (π y) := fun {x y} hxy ↦ by
    have hdist_xy := ((graphPower_adj_iff_ne_and_dist_le_of_isTree hT).mp hxy).2
    have hfx_U : f x ∈ U := Finset.mem_image_of_mem f (Finset.mem_univ x)
    have hfy_U : f y ∈ U := Finset.mem_image_of_mem f (Finset.mem_univ y)
    rcases hf_anc_dist x y hdist_xy with ⟨hanc_xy | hanc_yx, hdist_f⟩
    · rcases hρ_adj hfx_U hfy_U hanc_xy hdist_f with heq | hadj
      · exact Or.inl (congrArg e' (Subtype.ext heq))
      · refine Or.inr ?_; change G_blk.Adj (e'.symm (π x)) (e'.symm (π y)); simpa [π] using hadj
    · rw [@SimpleGraph.dist_comm _ T] at hdist_f
      rcases hρ_adj hfy_U hfx_U hanc_yx hdist_f with heq | hadj
      · exact Or.inl (congrArg e' (Subtype.ext heq.symm))
      · refine Or.inr ?_
        change G_blk.Adj (e'.symm (π x)) (e'.symm (π y)); simpa [π] using hadj.symm
  exact ⟨m', T', inferInstance, hm'_pos, hm'_le, hT'_tree, hT'_max, hT'_deg, hT'_ncard,
    isContained_strongProd_completeGraph_of_map π hπ_fiber hπ_adj⟩

/-- **Combined tree-clique strong-product embedding from induced-subgraph treewidth bounds**:
combining `exists_binary_tree_partition_power_of_induce` with
`exists_tree_strongProd_of_graphPower_binary_tree` embeds `G` into
`T' ⊠ SimpleGraph.completeGraph (Fin (2 * 2 ^ (k / 2 + 1) * 2 ^ k * s))` for a tree `T'` on
`m' ≤ |V| / s + 1` vertices of maximum degree at most `1 + 2 ^ k`. -/
theorem exists_tree_strongProd_of_induce_treewidth_bound
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    let k := treePowerStepParam Δ
    let s := treePowerSepParam Δ (Fintype.card V) t
    ∃ (m' : ℕ) (T' : SimpleGraph (Fin m')) (_ : DecidableRel T'.Adj),
      1 ≤ m' ∧ m' ≤ Fintype.card V / s + 1 ∧ T'.IsTree ∧ T'.maxDegree ≤ 1 + 2 ^ k ∧
      (∀ u : Fin m', T'.degree u ≤ 1 + 2 ^ k) ∧
      (∀ u : Fin m', (T'.neighborSet u).ncard ≤ 1 + 2 ^ k) ∧
      G ⊑ T' ⊠ SimpleGraph.completeGraph (Fin (2 * 2 ^ (k / 2 + 1) * 2 ^ k * s)) := by
  classical
  let k := treePowerStepParam Δ; let s := treePowerSepParam Δ (Fintype.card V) t
  obtain ⟨m, T, r, X, _, hm_bound, hT_tree, hdeg_r, hdeg_T, _, _, hX_cov, hX_le, _, hX_adj⟩ :=
    exists_binary_tree_partition_power_of_induce G hdeg ht_nonneg ht_mono htw
  have hv_ex : ∀ v : V, ∃ u : Fin m, v ∈ X u := fun v ↦ by
    obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp (hX_cov.symm ▸ Finset.mem_univ v); exact ⟨u, hvu⟩
  let bagOf : V → Fin m := fun v ↦ (hv_ex v).choose
  have hbag_mem : ∀ v : V, v ∈ X (bagOf v) := fun v ↦ (hv_ex v).choose_spec
  have hbag_fiber : ∀ u : Fin m, #(Finset.univ.filter (fun v : V ↦ bagOf v = u)) ≤ 2 * s :=
    fun u ↦ (Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2 ▸ hbag_mem v).trans
      (hX_le u)
  have hG_pow : G ⊑ graphPower T k ⊠ SimpleGraph.completeGraph (Fin (2 * s)) :=
    isContained_strongProd_completeGraph_of_map bagOf hbag_fiber
      fun {x y} hxy ↦ hX_adj hxy (bagOf x) (bagOf y) (hbag_mem x) (hbag_mem y)
  obtain ⟨m', T', hdec, hm'1, hm'm, hT'_tree, hT'_max, hT'_deg, hT'_nc, hpow_emb⟩ :=
    exists_tree_strongProd_of_graphPower_binary_tree hT_tree r hdeg_r hdeg_T
      ((by omega : 1 ≤ 2).trans (two_le_treePowerStepParam Δ))
  exact ⟨m', T', hdec, hm'1, hm'm.trans hm_bound, hT'_tree, hT'_max, hT'_deg, hT'_nc,
    isContained_strongProd_completeGraph_trans hG_pow hpow_emb (by ring)⟩

end Papers.arxiv_2307_12028
