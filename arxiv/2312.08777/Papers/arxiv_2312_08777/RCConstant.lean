module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2312_08777.Defs
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
/-!
# $(r, c)$-Constant Graphs, Long Flipping Intervals, and Sufficient Conditions
Section 5 of Caro, Lauri, Mifsud, Yuster, and Zarb, *Flip colouring of graphs*
(`arXiv:2312.08777v1`, `sections/section5.tex`, lines 1–74): `reznick_caro_yuster_triangular_decomp`
(Section 5.1 greedy triangular decomposition), `rcConst_exists_mem` and `rcConst_not_mem`
(Theorem 5.1(i)–(ii)), `rcConst_k_zero_counterexample` ($k = 0$ counterexample $K_4$ for $r = 3$),
`intervalFlippingThm_i`/`intervalFlippingThm_ii`/`intervalFlippingThm` (Theorem 5.2(i)–(ii)),
`sufficientKFlip` (Corollary 5.3), and `exists_edgeColoring_of_isRCConstant`.
-/
@[expose] public section
namespace Papers.arxiv_2312_08777
open SimpleGraph Finset

private lemma colorDeg_def {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorDeg C j v = ((C.labelGraph j).neighborSet v).ncard := rfl

private lemma colorClosedNeighEdges_def {V K : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorClosedNeighEdges C j v =
      (by classical
        exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w)) := by
  classical
  convert colorClosedNeighEdges_eq_card_filter C j v

private lemma closedNeighEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    closedNeighEdgeCount G v =
      (by classical
        exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w)) := by
  classical
  convert closedNeighEdgeCount_eq_card_filter G v

private lemma openNeighEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    openNeighEdgeCount G v =
      (by classical
        exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w)) := by
  classical
  convert openNeighEdgeCount_eq_card_filter G v

private lemma get_piBoxProd_choose {ι K : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    (C : ∀ i, (G i).EdgeLabeling K) {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y)
    {i : ι} (hadj : (G i).Adj (x i) (y i)) :
    (C (Classical.choose h)).get (x _) (y _) (Classical.choose_spec h).1 =
      (C i).get (x i) (y i) hadj := by
  have hi : Classical.choose h = i := by
    by_contra hne; exact (G i).ne_of_adj hadj ((Classical.choose_spec h).2 i (Ne.symm hne))
  subst hi; rfl
private noncomputable def piBoxProdEdgeLabeling {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) : (piBoxProd G).EdgeLabeling K :=
  EdgeLabeling.mk (fun x y h ↦ (C (Classical.choose h)).get (x _) (y _) (Classical.choose_spec h).1)
    fun x y ⟨i, hadj, heq⟩ ↦ (get_piBoxProd_choose C ⟨i, hadj.symm, fun k hk ↦ (heq k hk).symm⟩
      hadj.symm).trans (((C i).get_comm (y i) (x i) hadj).symm.trans
        (get_piBoxProd_choose C ⟨i, hadj, heq⟩ hadj).symm)
private lemma labelGraph_piBoxProdEdgeLabeling_adj {ι K : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) (j : K) (x y : ∀ i, V i) :
    ((piBoxProdEdgeLabeling C).labelGraph j).Adj x y ↔
      ∃ i, ((C i).labelGraph j).Adj (x i) (y i) ∧ ∀ k, k ≠ i → x k = y k := by
  simp only [EdgeLabeling.labelGraph_adj, piBoxProd_adj]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨_, ⟨(Classical.choose_spec h).1, hc⟩, (Classical.choose_spec h).2⟩,
    fun ⟨i, ⟨hadj, hc⟩, heq⟩ ↦
      ⟨⟨i, hadj, heq⟩, (get_piBoxProd_choose C ⟨i, hadj, heq⟩ hadj).trans hc⟩⟩
private lemma piBoxProd_triangle_coord {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {v x y : ∀ i, V i} {i i₁ i₂ : ι}
    (hadj : (G i).Adj (x i) (y i)) (heq : ∀ k, k ≠ i → x k = y k)
    (hadj₁ : (G i₁).Adj (v i₁) (x i₁)) (heq₁ : ∀ k, k ≠ i₁ → v k = x k)
    (hadj₂ : (G i₂).Adj (v i₂) (y i₂)) (heq₂ : ∀ k, k ≠ i₂ → v k = y k) :
    i₁ = i ∧ i₂ = i := by
  have hi₁ : i₁ = i := by
    by_contra hne; have hi₂ : i₂ = i := by
      by_contra h
      exact (G i).ne_of_adj hadj ((heq₁ i (Ne.symm hne)).symm.trans (heq₂ i (Ne.symm h)))
    subst hi₂; exact (G i₁).ne_of_adj hadj₁ ((heq₂ i₁ hne).trans (heq i₁ hne).symm)
  subst hi₁; refine ⟨rfl, ?_⟩; by_contra hne
  exact (G i₂).ne_of_adj hadj₂ ((heq₁ i₂ hne).trans (heq i₂ hne))
/-- Additivity of `colorDeg` across Cartesian box product factors (`Lemma 2.1`). -/
private theorem colorDeg_piBoxProdEdgeLabeling {ι K : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)}
    (C : ∀ i, (G i).EdgeLabeling K) (j : K) (v : ∀ i, V i) :
    colorDeg (piBoxProdEdgeLabeling C) j v = ∑ i : ι, colorDeg (C i) j (v i) := by
  classical
  let : Fintype (∀ i, V i) := @Fintype.ofFinite _ Pi.finite
  let : ∀ i, Fintype (V i) := fun _ ↦ Fintype.ofFinite _
  rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree,
    Finset.sum_congr rfl fun i _ ↦ by rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree],
    ← Finset.card_sigma]; symm
  refine Finset.card_bij (fun (p : Σ i : ι, V i) _ ↦ Function.update v p.1 p.2)
    (fun ⟨i, u⟩ hp ↦ by
      simp only [mem_sigma, mem_univ, mem_neighborFinset, true_and] at hp
      rw [mem_neighborFinset, labelGraph_piBoxProdEdgeLabeling_adj]
      exact ⟨i, by simpa using hp, fun k hk ↦ (Function.update_of_ne hk u v).symm⟩)
    (fun ⟨i₁, u₁⟩ hp₁ ⟨i₂, u₂⟩ _ hupd ↦ by
      have hi : i₁ = i₂ := by
        by_contra hne; have h1 := congr_fun hupd i₁; simp [hne] at h1
        exact ((C i₁).labelGraph j).ne_of_adj (by simpa using hp₁) h1.symm
      subst hi; simpa using congr_fun hupd i₁)
    fun w hw ↦ by
      obtain ⟨i, ha, hq⟩ :=
        (labelGraph_piBoxProdEdgeLabeling_adj C j v w).mp ((mem_neighborFinset _ _ _).mp hw)
      exact ⟨⟨i, w i⟩, by simp [mem_neighborFinset, ha], funext fun k ↦ by
        rcases eq_or_ne k i with rfl | hki; · simp
        · simp [hki, hq k hki]⟩
/-- Additivity of `colorClosedNeighEdges` across Cartesian box product factors (`Lemma 2.1`). -/
private theorem colorClosedNeighEdges_piBoxProdEdgeLabeling {ι K : Type*} [Fintype ι]
    [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (C : ∀ i, (G i).EdgeLabeling K) (j : K) (v : ∀ i, V i) :
    colorClosedNeighEdges (piBoxProdEdgeLabeling C) j v =
      ∑ i : ι, colorClosedNeighEdges (C i) j (v i) := by
  classical
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, colorDeg_piBoxProdEdgeLabeling,
    Finset.sum_congr rfl fun i _ ↦ colorClosedNeighEdges_eq_open_add_colorDeg (C i) j (v i),
    Finset.sum_add_distrib, colorOpenNeighEdges_eq_card_filter,
    Finset.sum_congr rfl fun i _ ↦ colorOpenNeighEdges_eq_card_filter (C i) j (v i),
    ← Finset.card_sigma]
  congr 1; symm
  refine Finset.card_bij (fun (p : Σ i : ι, Sym2 (V i)) _ ↦ p.2.map (Function.update v p.1))
    (fun ⟨i, e⟩ hp ↦ Sym2.ind (fun a b hp ↦ by
      simp only [mem_sigma, mem_univ, mem_filter, mem_edgeFinset, Sym2.map_mk, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, true_and] at hp ⊢
      exact ⟨(labelGraph_piBoxProdEdgeLabeling_adj C j _ _).mpr ⟨i, by simpa using hp.1,
          fun k hk ↦ (Function.update_of_ne hk a v).trans (Function.update_of_ne hk b v).symm⟩,
        ⟨i, by simpa using hp.2.1, fun k hk ↦ (Function.update_of_ne hk a v).symm⟩,
        ⟨i, by simpa using hp.2.2, fun k hk ↦ (Function.update_of_ne hk b v).symm⟩⟩) e hp)
    (fun ⟨i₁, e₁⟩ hp₁ ⟨i₂, e₂⟩ _ hmap ↦ Sym2.ind (fun a₁ b₁ hp₁ hmap ↦ Sym2.ind (fun a₂ b₂ hmap ↦ by
      simp only [mem_sigma, mem_univ, mem_filter, mem_edgeFinset, true_and, Sym2.map_mk] at hp₁ hmap
      have hi : i₁ = i₂ := by
        by_contra hne
        have hfix : ∀ u d, Function.update v i₁ u = Function.update v i₂ d → u = v i₁ :=
          fun u d h ↦ by simpa [hne] using congr_fun h i₁
        rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ((C i₁).labelGraph j).ne_of_adj hp₁.1 ((hfix _ _ h1).trans (hfix _ _ h2).symm)
      subst hi; congr 1; exact Sym2.map.injective (Function.update_injective v i₁) hmap) e₂ hmap)
      e₁ hp₁ hmap)
    fun e he ↦ Sym2.ind (fun x y he ↦ by
      simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        piBoxProd_adj] at he
      obtain ⟨i, hadj, heq⟩ := (labelGraph_piBoxProdEdgeLabeling_adj C j x y).mp he.1
      obtain ⟨i₁, hadj₁, heq₁⟩ := he.2.1; obtain ⟨i₂, hadj₂, heq₂⟩ := he.2.2
      obtain ⟨hi₁, hi₂⟩ :=
        piBoxProd_triangle_coord ((C i).labelGraph_le hadj) heq hadj₁ heq₁ hadj₂ heq₂
      subst i₁; subst i₂
      have hupd : ∀ {z : ∀ k, V k}, (∀ k, k ≠ i → v k = z k) → Function.update v i (z i) = z :=
        fun hzk ↦ funext fun k ↦ by
          rcases eq_or_ne k i with rfl | hki; · simp
          · simp [hki, hzk k hki]
      exact ⟨⟨i, s(x i, y i)⟩, by
        simp only [mem_sigma, mem_univ, mem_filter, mem_edgeFinset, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq, true_and]; exact ⟨hadj, hadj₁, hadj₂⟩,
        by simp only [Sym2.map_mk, hupd heq₁, hupd heq₂]⟩) e he
private lemma colorClosedNeighEdges_eq_closedNeighEdgeCount {V K : Type*} [Fintype V]
    {H : SimpleGraph V} (C : H.EdgeLabeling K) (j : K) (v : V) (hlg : C.labelGraph j = H) :
    colorClosedNeighEdges C j v = closedNeighEdgeCount H v := by
  classical
  rw [colorClosedNeighEdges_eq_card_filter, closedNeighEdgeCount_eq_card_filter]
  exact congr_arg Finset.card (Finset.ext fun _ ↦ by simp [mem_filter, mem_edgeFinset, hlg])
private lemma piBoxProd_rcConstant_counts {k : ℕ} {V : Fin k → Type*}
    [∀ j, Fintype (V j)] {H : ∀ j, SimpleGraph (V j)} {r c : Fin k → ℕ}
    (hH : ∀ j, IsRCConstant (H j) (r j) (c j)) :
    let C : ∀ j, (H j).EdgeLabeling (Fin k) :=
      fun j ↦ EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl
    ∀ (v : ∀ j, V j) (j : Fin k), colorDeg (piBoxProdEdgeLabeling C) j v = r j ∧
      colorClosedNeighEdges (piBoxProdEdgeLabeling C) j v = r j + c j := by
  classical
  intro C v j
  have hlg_eq : (C j).labelGraph j = H j := by
    ext x y; simp only [C, EdgeLabeling.labelGraph_adj]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩
  have hlg_ne : ∀ i ≠ j, (C i).labelGraph j = ⊥ := fun i hij ↦ by
    ext x y; simp only [C, EdgeLabeling.labelGraph_adj, bot_adj]
    exact ⟨fun ⟨_, h⟩ ↦ hij h, False.elim⟩
  refine ⟨?_, ?_⟩
  · rw [colorDeg_piBoxProdEdgeLabeling,
      Finset.sum_eq_single j (fun i _ hij ↦ by simp [colorDeg_def, hlg_ne i hij]) (by simp)]
    simp only [colorDeg_def, hlg_eq]; exact (hH j).1 (v j)
  · rw [colorClosedNeighEdges_piBoxProdEdgeLabeling,
      Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [colorClosedNeighEdges_eq_card_filter]; simp [hlg_ne i hij]) (by simp),
      colorClosedNeighEdges_eq_closedNeighEdgeCount (C j) j (v j) hlg_eq]
    exact (hH j).closedNeighEdgeCount_eq (v j)
private def TriangleColorClosed {V K : Type*} (G : SimpleGraph V) (C : G.EdgeLabeling K)
    (S : Set K) : Prop := ∀ (c : K), c ∈ S → ∀ (v x y : V),
  ((C.labelGraph c).Adj x y) → G.Adj v x → G.Adj v y →
    (C.colorSubgraph S).Adj v x ∧ (C.colorSubgraph S).Adj v y
private lemma triangleColorClosed_const {V K : Type*} (G : SimpleGraph V) (j₀ : K) (S : Set K) :
    TriangleColorClosed G (EdgeLabeling.mk (fun _ _ _ ↦ j₀) fun _ _ _ ↦ rfl) S :=
  fun c hc _ _ _ hadj hvx hvy ↦ by
  simp only [EdgeLabeling.labelGraph_adj] at hadj
  have hjc : j₀ = c := hadj.2
  exact ⟨⟨hvx, hjc.symm ▸ hc⟩, ⟨hvy, hjc.symm ▸ hc⟩⟩
private lemma triangleColorClosed_of_triangleFree {V K : Type*} {G : SimpleGraph V}
    (htf : ∀ v x y : V, G.Adj v x → G.Adj v y → ¬ G.Adj x y) (C : G.EdgeLabeling K) (S : Set K) :
    TriangleColorClosed G C S :=
  fun _ _ v x y hadj hvx hvy ↦ False.elim (htf v x y hvx hvy (C.labelGraph_le hadj))
private theorem isFlipSequence_of_piBoxProd_subseq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {m : ℕ} {F : ∀ i, SimpleGraph (V i)} (C : ∀ i, (F i).EdgeLabeling (Fin (m + 1)))
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k → Fin (m + 1)) (hf : StrictMono f)
    (htri_ok : ∀ i, TriangleColorClosed (F i) (C i) (Set.range f))
    {d e : Fin (m + 1) → ℕ} (hd_mono : StrictMono d)
    (hdeg : ∀ (v : ∀ i, V i) (c : Fin (m + 1)), colorDeg (piBoxProdEdgeLabeling C) c v = d c)
    (hclosed : ∀ (v : ∀ i, V i) (c : Fin (m + 1)),
      colorClosedNeighEdges (piBoxProdEdgeLabeling C) c v = e c)
    (hd_pos : ∀ j : Fin k, 0 < d (f j)) (he_anti : ∀ {i j : Fin k}, i < j → e (f j) < e (f i)) :
    IsFlipSequence (fun j : Fin k ↦ d (f j)) := by
  classical
  let Cprod := piBoxProdEdgeLabeling C; let G' := Cprod.colorSubgraph (Set.range f)
  let C' : G'.EdgeLabeling (Fin k) := EdgeLabeling.mk (fun x y h ↦ Classical.choose h.2)
    fun x y h ↦ hf.injective ((Classical.choose_spec h.symm.2).trans
      ((Cprod.get_comm y x h.1).symm.trans (Classical.choose_spec h.2).symm))
  have hlg_eq : ∀ j : Fin k, C'.labelGraph j = Cprod.labelGraph (f j) := fun j ↦ by
    ext x y; simp only [EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨hG', hj⟩ ↦ ⟨hG'.1, (Classical.choose_spec hG'.2).symm.trans (congr_arg f hj)⟩,
      fun ⟨hG, hcol⟩ ↦ ⟨⟨hG, ⟨j, hcol.symm⟩⟩,
        hf.injective ((Classical.choose_spec (⟨hG, ⟨j, hcol.symm⟩⟩ : G'.Adj x y).2).trans hcol)⟩⟩
  have htri_prod : TriangleColorClosed (piBoxProd F) Cprod (Set.range f) := by
    rintro c ⟨j₀, rfl⟩ v x y hadj hvx hvy
    obtain ⟨i, hadj_i, heq⟩ := (labelGraph_piBoxProdEdgeLabeling_adj C (f j₀) x y).mp hadj
    obtain ⟨i₁, hadj₁, heq₁⟩ := hvx; obtain ⟨i₂, hadj₂, heq₂⟩ := hvy
    obtain ⟨hi₁, hi₂⟩ :=
      piBoxProd_triangle_coord ((C i).labelGraph_le hadj_i) heq hadj₁ heq₁ hadj₂ heq₂
    subst i₁; subst i₂
    obtain ⟨⟨hx_fi, j₁, hj₁⟩, ⟨hy_fi, j₂, hj₂⟩⟩ :=
      htri_ok i (f j₀) ⟨j₀, rfl⟩ (v i) (x i) (y i) hadj_i hadj₁ hadj₂
    exact ⟨⟨⟨i, hx_fi, heq₁⟩,
        ⟨j₁, ((get_piBoxProd_choose C ⟨i, hx_fi, heq₁⟩ hx_fi).trans hj₁.symm).symm⟩⟩,
      ⟨⟨i, hy_fi, heq₂⟩,
        ⟨j₂, ((get_piBoxProd_choose C ⟨i, hy_fi, heq₂⟩ hy_fi).trans hj₂.symm).symm⟩⟩⟩
  refine IsSeqFlipGraph.isFlipSequence ⟨C', ⟨hk, inferInstance, hd_mono.comp hf, hd_pos,
    fun v j ↦ by simp only [colorDeg_def, hlg_eq j]; exact hdeg v (f j), fun v i j hij ↦ ?_⟩⟩
  have hclosed_eq : ∀ u, colorClosedNeighEdges C' u v = colorClosedNeighEdges Cprod (f u) v := by
    intro u; repeat rw [colorClosedNeighEdges_eq_open_add_colorDeg]
    congr 1
    · rw [colorOpenNeighEdges_eq_card_filter, colorOpenNeighEdges_eq_card_filter]
      refine congr_arg Finset.card (Finset.ext fun edge ↦ ?_)
      simp only [hlg_eq u, mem_filter, mem_edgeFinset]; refine and_congr_right fun hedge ↦ ?_
      refine Sym2.ind (fun x y hedge ↦ ?_) edge hedge
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.1, hy.1⟩, fun ⟨hx, hy⟩ ↦ htri_prod (f u) ⟨u, rfl⟩ v x y hedge hx hy⟩
    · simp only [colorDeg_def, hlg_eq u]
  rw [hclosed_eq j, hclosed_eq i, hclosed v (f j), hclosed v (f i)]; exact he_anti hij
private lemma rpow_three_halves_eq_mul_sqrt (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 by norm_num,
    Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
private lemma two_mul_add_ten_mul_sqrt_le_sq {r c : ℕ}
    (hc : (c : ℝ) ≤ (r : ℝ) ^ 2 / 2 - 5 * (r : ℝ) ^ ((3 : ℝ) / 2)) :
    2 * c + 10 * r * Nat.sqrt r ≤ r ^ 2 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsqrt_le : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt r))]
    exact Real.sqrt_le_sqrt
      (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le r : (Nat.sqrt r) ^ 2 ≤ r))
  rw [rpow_three_halves_eq_mul_sqrt (r : ℝ) hr0] at hc
  exact_mod_cast (by nlinarith : (2 * c + 10 * r * Nat.sqrt r : ℝ) ≤ (r ^ 2 : ℝ))
private lemma greedy_sqrt_step {c₁ c₂ t₂ : ℕ} (hc₁ : 1 ≤ c₁)
    (hsq2 : (t₂ - 1) ^ 2 ≤ 2 * c₁) (hc₂ : c₂ ≤ t₂ - 1)
    (hch2 : Nat.choose t₂ 2 ≤ c₁ ∧ c₂ = c₁ - Nat.choose t₂ 2) :
    1 + (t₂ - 1) + 3 * Nat.sqrt (2 * c₂) ≤ 3 * Nat.sqrt (2 * c₁) := by
  set m := Nat.sqrt (2 * c₁); set s := Nat.sqrt (2 * c₂)
  have hm_lt : 2 * c₁ < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (2 * c₁)
  have hs_sq : s * s ≤ 2 * c₂ := Nat.sqrt_le (2 * c₂)
  have hsq' : (t₂ - 1) * (t₂ - 1) ≤ 2 * c₁ := by simpa [sq] using hsq2
  have ht_le_m : t₂ - 1 ≤ m := Nat.le_sqrt.mpr hsq'
  have hm_pos : 1 ≤ m := Nat.le_sqrt.mpr (show 1 * 1 ≤ 2 * c₁ by omega)
  have hstep : ∀ b : ℕ, 3 * s + 1 ≤ 2 * b → b * b ≤ 2 * c₁ → 1 + (t₂ - 1) + 3 * s ≤ 3 * m :=
    fun b hsb hbb ↦ by have : b ≤ m := Nat.le_sqrt.mpr hbb; omega
  by_cases hs3 : s ≤ 3
  · interval_cases hsv : s
    · omega
    · simp at hs_sq; have ht2 : 2 ≤ t₂ := by omega
      have : 2 ≤ c₁ := by
        by_contra hle
        have ht1 : t₂ - 1 ≤ 1 := by nlinarith
        have ht_eq : t₂ = 2 := by omega
        subst ht_eq; simp at hch2; omega
      exact hstep 2 (by omega) (by omega)
    · simp at hs_sq; have ht3 : 3 ≤ t₂ := by omega
      have hch3 : Nat.choose 3 2 = 3 := by decide
      have hch4 : Nat.choose 4 2 = 6 := by decide
      have : 5 ≤ c₁ := by
        by_contra hle
        have ht1 : t₂ - 1 ≤ 2 := by nlinarith
        rcases (show t₂ = 3 ∨ t₂ = 4 by omega) with rfl | rfl
        · rw [hch3] at hch2; omega
        · rw [hch4] at hch2; omega
      by_cases ht3eq : t₂ = 3
      · subst ht3eq
        have hm3 : 3 ≤ m := Nat.le_sqrt.mpr (by omega)
        omega
      · have h4c := Nat.choose_le_choose 2 (show 4 ≤ t₂ by omega)
        rw [hch4] at h4c
        exact hstep 4 (by omega) (by omega)
    · simp at hs_sq; have h6c := (Nat.choose_le_choose 2 (show 6 ≤ t₂ by omega)).trans hch2.1
      rw [show Nat.choose 6 2 = 15 by decide] at h6c; exact hstep 5 (by omega) (by omega)
  · nlinarith
private lemma exists_greedy_triangular_list :
    ∀ c : ℕ, ∃ L : List ℕ,
      (∀ x ∈ L, 2 ≤ x) ∧ (L.map (fun x ↦ Nat.choose x 2)).sum = c ∧ (c = 0 → L = []) ∧
      (0 < c → ∃ t₁ c₁ : ℕ, 2 ≤ t₁ ∧ (t₁ - 1) ^ 2 ≤ 2 * c ∧ c₁ ≤ t₁ - 1 ∧
        Nat.choose t₁ 2 ≤ c ∧ c₁ = c - Nat.choose t₁ 2 ∧
        L.sum ≤ (t₁ - 1) + 3 * Nat.sqrt (2 * c₁) + 1) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · exact ⟨[], by simp, by simp, fun _ ↦ rfl, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    · let S : Finset ℕ := (Finset.range (2 * c + 3)).filter fun t ↦ Nat.choose t 2 ≤ c
      have h2S : 2 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (by decide : Nat.choose 2 2 ≤ 1).trans hcpos⟩
      let t₁ := S.max' ⟨2, h2S⟩; have ht₁_ge2 : 2 ≤ t₁ := Finset.le_max' S 2 h2S
      have ht₁_le_c : Nat.choose t₁ 2 ≤ c := (Finset.mem_filter.mp (Finset.max'_mem S ⟨2, h2S⟩)).2
      have h2ch : 2 * Nat.choose t₁ 2 = t₁ * (t₁ - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t₁).two_dvd
      have ht₁_lt : t₁ + 1 < 2 * c + 3 := by
        rcases t₁ with _ | _ | t
        · omega
        · omega
        · simp only [Nat.add_sub_cancel] at h2ch; nlinarith
      have hc_lt_succ : c < Nat.choose (t₁ + 1) 2 := by
        by_contra hnot; push Not at hnot
        have := Finset.le_max' S (t₁ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₁_lt, hnot⟩); omega
      have hchoose_succ : Nat.choose (t₁ + 1) 2 = Nat.choose t₁ 2 + t₁ := by
        rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
      have hsq1 : (t₁ - 1) ^ 2 ≤ 2 * c := by
        have : (t₁ - 1) + 1 = t₁ := Nat.sub_add_cancel (by omega); nlinarith
      let c₁ := c - Nat.choose t₁ 2; have hc₁_le : c₁ ≤ t₁ - 1 := by have := ht₁_ge2; omega
      have hch_ge1 := Nat.choose_le_choose 2 ht₁_ge2; simp at hch_ge1
      obtain ⟨L₁, hL₁_ge2, hL₁_sum, hL₁_zero, hL₁_pos⟩ := ih c₁ (by omega)
      refine ⟨t₁ :: L₁, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ht₁_ge2) (hL₁_ge2 x),
        by simp only [List.map_cons, List.sum_cons, hL₁_sum]; exact Nat.add_sub_of_le ht₁_le_c,
        fun h ↦ absurd h (by omega),
        fun _ ↦ ⟨t₁, c₁, ht₁_ge2, hsq1, hc₁_le, ht₁_le_c, rfl, ?_⟩⟩
      rcases Nat.eq_zero_or_pos c₁ with hc₁0 | hc₁pos
      · rw [hL₁_zero hc₁0]; simp; omega
      · obtain ⟨t₂, c₂, _, hsq2, hc₂_le, hch2_le, hch2_eq, hL₁_bound⟩ := hL₁_pos hc₁pos
        have := greedy_sqrt_step hc₁pos hsq2 hc₂_le ⟨hch2_le, hch2_eq⟩; simp at hL₁_bound ⊢; omega
/-- **Reznick–Caro–Yuster greedy triangular decomposition** (`Section 5.1`, lines 22–24):
every `r, c : ℕ` with `c ≤ r ^ 2 / 2 - 5 * r ^ (3 / 2)` admits positive integers `a_1, ..., a_s`
summing to `r` such that `∑ j, Nat.choose (a j) 2 = c`. -/
theorem reznick_caro_yuster_triangular_decomp {r c : ℕ}
    (hc : (c : ℝ) ≤ (r : ℝ) ^ 2 / 2 - 5 * (r : ℝ) ^ ((3 : ℝ) / 2)) :
    ∃ (s : ℕ) (a : Fin s → ℕ),
      (∀ j : Fin s, 1 ≤ a j) ∧ ∑ j : Fin s, a j = r ∧ ∑ j : Fin s, Nat.choose (a j) 2 = c := by
  have hnat := two_mul_add_ten_mul_sqrt_le_sq hc
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hc0 : c = 0 := by simpa using hnat
    subst hc0; exact ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp, by simp⟩
  · obtain ⟨L, hL_ge2, hL_choose, hL_zero, hL_pos⟩ := exists_greedy_triangular_list c
    have hL_sum_le : L.sum ≤ r := by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [hL_zero rfl]; simp
      · obtain ⟨t₁, c₁, _, hsq1, hc₁_le, _, _, hL_bound⟩ := hL_pos hcpos
        let q := Nat.sqrt r; have hq_sq := Nat.sqrt_le r; have hlt_q1 := Nat.lt_succ_sqrt r
        have h10q_le : 10 * q ≤ r := by nlinarith
        have hq9 : 9 ≤ q := by nlinarith
        have ht₁_sub : t₁ - 1 ≤ r - 5 * q := Nat.mul_self_le_mul_self_iff.mp (by
          rw [sq] at hsq1; zify [show 5 * q ≤ r by omega] at hsq1 ⊢; nlinarith)
        have hsqrt_c₁ : 3 * Nat.sqrt (2 * c₁) ≤ 5 * q - 1 := Nat.mul_self_le_mul_self_iff.mp (by
          have hsq2 := Nat.sqrt_le (2 * c₁); have ht₁_le_r : t₁ - 1 ≤ r := by omega
          zify [show 1 ≤ 5 * q by omega] at hsq2 ⊢; nlinarith)
        omega
    let L' := L ++ List.replicate (r - L.sum) 1
    refine ⟨L'.length, fun j ↦ L'[j.val], fun j ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp (List.getElem_mem (l := L') j.isLt) with hL | hrep
      · exact le_trans (by decide) (hL_ge2 _ hL)
      · dsimp only; rw [(List.mem_replicate.mp hrep).2]
    · rw [← List.sum_ofFn, List.ofFn_getElem]; simp [L', List.sum_append, List.sum_replicate]; omega
    · rw [← List.sum_ofFn, show List.ofFn (fun j ↦ Nat.choose L'[j.val] 2) =
        L'.map (fun x ↦ Nat.choose x 2) from List.ext_getElem (by simp) (by simp)]
      simp [L', List.map_append, hL_choose, List.map_replicate]
private lemma closedNeighEdgeCount_top_fin (n : ℕ) (v : Fin n) :
    closedNeighEdgeCount (⊤ : SimpleGraph (Fin n)) v = Nat.choose n 2 := by
  classical
  have htop_card : #(⊤ : SimpleGraph (Fin n)).edgeFinset = Nat.choose n 2 := by
    simpa [Fintype.card_fin] using
      (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  have hfilt : ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter
      fun e ↦ ∀ w ∈ e, w = v ∨ (⊤ : SimpleGraph (Fin n)).Adj v w) =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w _ ↦ (em (w = v)).imp_right Ne.symm⟩⟩
  rw [closedNeighEdgeCount_eq_card_filter, hfilt]
  convert htop_card
private lemma isRCConstant_top_fin (m : ℕ) :
    IsRCConstant (⊤ : SimpleGraph (Fin (m + 1))) m (Nat.choose m 2) := by
  classical
  have hdeg : ∀ v : Fin (m + 1), (⊤ : SimpleGraph (Fin (m + 1))).degree v = m := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, show (⊤ : SimpleGraph (Fin (m + 1))).neighborFinset v =
      Finset.univ.erase v by ext u; simp [ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; simp
  refine ⟨fun v ↦ by rw [SimpleGraph.ncard_neighborSet, hdeg v], fun v ↦ ?_⟩
  have hcl := closedNeighEdgeCount_top_fin (m + 1) v
  rw [closedNeighEdgeCount_eq_open_add_degree, hdeg v, Nat.choose_succ_succ] at hcl
  simp at hcl; omega
private lemma isRCConstant_of_unitLabeling {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling Unit) (hlg : C.labelGraph () = G) {r c : ℕ}
    (hd : ∀ v, colorDeg C () v = r) (hcl : ∀ v, colorClosedNeighEdges C () v = r + c) :
    IsRCConstant G r c := by
  classical
  refine ⟨fun v ↦ by simpa [colorDeg_def, hlg] using hd v, fun v ↦ ?_⟩
  have h1 := closedNeighEdgeCount_eq_open_add_degree G v
  have h2 := (colorClosedNeighEdges_eq_closedNeighEdgeCount C () v hlg).symm.trans (hcl v)
  rw [← hlg] at h1; rw [← colorDeg_eq_degree, hd v] at h1; rw [hlg] at h1; omega
/-- **Theorem 5.1(i)** (`RC_Const_Exists`, `sections/section5.tex`, lines 17, 22–25):
for every `r, c : ℕ` with `c ≤ r ^ 2 / 2 - 5 * r ^ (3 / 2)`, `c ∈ rcSpectrum r`, realized by the
Cartesian product `□_{j=1}^s K_{a_j + 1}`. -/
theorem rcConst_exists_mem {r c : ℕ}
    (hc : (c : ℝ) ≤ (r : ℝ) ^ 2 / 2 - 5 * (r : ℝ) ^ ((3 : ℝ) / 2)) :
    c ∈ rcSpectrum r := by
  classical
  obtain ⟨s, a, _, hsum_r, hsum_c⟩ := reznick_caro_yuster_triangular_decomp hc
  let V := fun j : Fin s ↦ Fin (a j + 1)
  let G : SimpleGraph (∀ j : Fin s, V j) := piBoxProd fun j : Fin s ↦ (⊤ : SimpleGraph (V j))
  let C : ∀ j : Fin s, (⊤ : SimpleGraph (V j)).EdgeLabeling Unit :=
    fun _ ↦ EdgeLabeling.mk (fun _ _ _ ↦ ()) fun _ _ _ ↦ rfl
  have hlg : (piBoxProdEdgeLabeling C).labelGraph () = G := by
    ext x y; simp only [EdgeLabeling.labelGraph_adj, piBoxProdEdgeLabeling]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩
  have hlg_j : ∀ j : Fin s, (C j).labelGraph () = (⊤ : SimpleGraph (V j)) :=
    fun j ↦ by ext x y; simp [C]
  have hrc : IsRCConstant G r c := by
    refine isRCConstant_of_unitLabeling (piBoxProdEdgeLabeling C) hlg ?_ ?_
    · intro v; rw [colorDeg_piBoxProdEdgeLabeling, ← hsum_r]; exact Finset.sum_congr rfl
        fun j _ ↦ by simp only [colorDeg_def, hlg_j j]; exact (isRCConstant_top_fin (a j)).1 (v j)
    · intro v
      rw [colorClosedNeighEdges_piBoxProdEdgeLabeling, ← hsum_r, ← hsum_c, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        (colorClosedNeighEdges_eq_closedNeighEdgeCount (C j) () (v j) (hlg_j j)).trans
          ((isRCConstant_top_fin (a j)).closedNeighEdgeCount_eq (v j))
  let e := Fintype.equivFin (∀ j : Fin s, V j)
  refine ⟨Fintype.card (∀ j : Fin s, V j), G.map e.toEmbedding, ?_, hrc.of_iso (Iso.map e G)⟩
  rw [Fintype.card_pi]; exact Finset.prod_pos fun j _ ↦ by simp [V]
/-- **Theorem 5.1(ii)** (`RC_Const_Exists`, `sections/section5.tex`, lines 18, 27–32):
for `1 ≤ k` and `3 * k ≤ r`, `Nat.choose r 2 - k ∉ rcSpectrum r`. -/
theorem rcConst_not_mem {r k : ℕ} (hk : 1 ≤ k) (hrk : 3 * k ≤ r) :
    Nat.choose r 2 - k ∉ rcSpectrum r := by
  classical
  rintro ⟨n, H, hn, hdeg, hopen⟩
  have hcard_N : ∀ u : Fin n, #(H.neighborFinset u) = r := fun u ↦ by
    rw [card_neighborFinset_eq_degree, ← H.ncard_neighborSet u, hdeg u]
  let nonAdj : Fin n → Finset (Fin n × Fin n) := fun u ↦
    (H.neighborFinset u ×ˢ H.neighborFinset u).filter fun p ↦ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  have hmem_nonAdj : ∀ {u a b}, H.Adj u a → H.Adj u b → a ≠ b → ¬ H.Adj a b → (a, b) ∈ nonAdj u :=
    fun hua hub hne hnab ↦ by
      simp [nonAdj, mem_filter, mem_product, mem_neighborFinset, hua, hub, hne, hnab]
  have hnonAdj_card : ∀ u : Fin n, #(nonAdj u) = 2 * k := by
    intro u; let N := H.neighborFinset u; let adjP := (N ×ˢ N).filter fun p ↦ H.Adj p.1 p.2
    have hpart : N.offDiag = adjP ∪ nonAdj u := by
      ext ⟨a, b⟩; simp only [Finset.mem_offDiag, adjP, nonAdj, mem_filter, mem_union, mem_product]
      exact ⟨fun ⟨ha, hb, hne⟩ ↦ (em (H.Adj a b)).elim (fun h ↦ Or.inl ⟨⟨ha, hb⟩, h⟩)
        (fun h ↦ Or.inr ⟨⟨ha, hb⟩, hne, h⟩), fun h ↦ h.elim
        (fun ⟨⟨ha, hb⟩, h⟩ ↦ ⟨ha, hb, H.ne_of_adj h⟩) (fun ⟨⟨ha, hb⟩, hne, _⟩ ↦ ⟨ha, hb, hne⟩)⟩
    have hadj_card : #adjP = 2 * openNeighEdgeCount H u := by
      rw [openNeighEdgeCount_def]
      refine (Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n ↦ s(p.1, p.2))
          (t := H.edgeFinset.filter fun e ↦ ∀ w ∈ e, H.Adj u w) fun p hp ↦ by
            have hp' : p ∈ N ×ˢ N ∧ H.Adj p.1 p.2 := Finset.mem_filter.mp hp
            refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp'.2, ?_⟩
            simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
            exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_product.mp hp'.1).1,
              (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_product.mp hp'.1).2⟩).trans ?_
      have hfib_card : ∀ e ∈ H.edgeFinset.filter fun e ↦ ∀ w ∈ e, H.Adj u w,
          (adjP.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
        refine Sym2.ind (fun a b he1 he2 ↦ ?_) e he1 he2
        have hfib : (adjP.filter fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩; dsimp only [adjP]
          simp only [Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
            Prod.mk.injEq, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he2 ⊢
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
            (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨(mem_neighborFinset _ _ _).mpr (hx ▸ he2.1),
              (mem_neighborFinset _ _ _).mpr (hy ▸ he2.2)⟩,
              hx ▸ hy ▸ (SimpleGraph.mem_edgeFinset.mp he1)⟩, Or.inl ⟨hx, hy⟩⟩)
            (fun ⟨hx, hy⟩ ↦ ⟨⟨⟨(mem_neighborFinset _ _ _).mpr (hx ▸ he2.2),
              (mem_neighborFinset _ _ _).mpr (hy ▸ he2.1)⟩,
              hx ▸ hy ▸ (SimpleGraph.mem_edgeFinset.mp he1).symm⟩, Or.inr ⟨hx, hy⟩⟩)⟩
        rw [hfib, Finset.card_pair fun h ↦
          H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he1) (Prod.mk.inj h).1]
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
      convert rfl
    have hunion := (congr_arg Finset.card hpart).trans (Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
        (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2))
    rw [Finset.offDiag_card, hcard_N u, ← Nat.mul_sub_one] at hunion
    have hchoose : 2 * Nat.choose r 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have hk_le : k ≤ Nat.choose r 2 := by rcases r with _ | r' <;> simp_all <;> nlinarith
    have hop := hopen u; omega
  let v₀ : Fin n := ⟨0, hn⟩; let closedN₀ : Finset (Fin n) := insert v₀ (H.neighborFinset v₀)
  have hcard_closedN₀ : #closedN₀ = r + 1 := by simp [closedN₀, hcard_N v₀]
  let bad : Finset (Fin n) := (nonAdj v₀).image Prod.fst; let U : Finset (Fin n) := closedN₀ \ bad
  have hU_ge : k + 1 ≤ #U := by
    have h1 : #closedN₀ - #bad ≤ #U := Finset.le_card_sdiff bad closedN₀
    have h2 : #bad ≤ 2 * k := Finset.card_image_le.trans_eq (hnonAdj_card v₀); omega
  have hU_sub : ∀ u ∈ U, H.neighborFinset u ⊆ closedN₀ := fun u hu ↦ by
    have hu_mem : u ∈ closedN₀ := Finset.sdiff_subset hu
    have hsub_eq : closedN₀.erase u = H.neighborFinset u := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        obtain ⟨hzu, hz_mem⟩ := Finset.mem_erase.mp hz
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hu_mem with rfl | huv₀
        · exact (mem_neighborFinset _ _ _).mp ((Finset.mem_insert.mp hz_mem).resolve_left hzu)
        · rw [mem_neighborFinset] at huv₀
          rcases Finset.mem_insert.mp hz_mem with rfl | hzv₀; · exact huv₀.symm
          · rw [mem_neighborFinset] at hzv₀; by_contra hnot
            exact (Finset.mem_sdiff.mp hu).2
              (Finset.mem_image.mpr ⟨(u, z), hmem_nonAdj huv₀ hzv₀ hzu.symm hnot, rfl⟩))
      (by rw [Finset.card_erase_of_mem hu_mem, hcard_closedN₀, hcard_N u]; omega)
    rw [← hsub_eq]; exact Finset.erase_subset u closedN₀
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp (by rw [hnonAdj_card v₀]; omega : 0 < #(nonAdj v₀))
  simp only [nonAdj, mem_filter, mem_product, mem_neighborFinset] at hxy
  have hx_bad : x ∈ bad :=
    Finset.mem_image.mpr ⟨(x, y), hmem_nonAdj hxy.1.1 hxy.1.2 hxy.2.1 hxy.2.2, rfl⟩
  obtain ⟨w, hwx, hw_not_closed⟩ : ∃ w ∈ H.neighborFinset x, w ∉ closedN₀ := by
    by_contra hnot; push Not at hnot
    have hx_closed : x ∈ closedN₀ :=
      Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hxy.1.1)
    have heq : H.neighborFinset x = closedN₀.erase x := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ Finset.mem_erase.mpr ⟨by rintro rfl; simp at hz, hnot z hz⟩)
      (by rw [Finset.card_erase_of_mem hx_closed, hcard_closedN₀, hcard_N x]; omega)
    have hy_mem : y ∈ closedN₀.erase x := Finset.mem_erase.mpr
      ⟨hxy.2.1.symm, Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hxy.1.2)⟩
    exact hxy.2.2 ((mem_neighborFinset _ _ _).mp (heq ▸ hy_mem))
  have hw_not_U : w ∉ U := fun hwU ↦ hw_not_closed (Finset.sdiff_subset hwU)
  have hUx : ∀ u ∈ U, H.Adj x u ∧ ¬ H.Adj w u := fun u hu ↦
    ⟨by rcases Finset.mem_insert.mp (Finset.sdiff_subset hu) with rfl | huv₀
        · exact hxy.1.1.symm
        · rw [mem_neighborFinset] at huv₀; by_contra hnot
          exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨(u, x), hmem_nonAdj huv₀ hxy.1.1
            (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hx_bad)) fun h ↦ hnot h.symm, rfl⟩),
     fun hadj ↦ hw_not_closed (hU_sub u hu (by simpa using hadj.symm))⟩
  have hle_nonAdj : #U + #U ≤ #(nonAdj x) := by
    nth_rw 1 [← Finset.card_image_of_injective U (Prod.mk_right_injective w)]
    rw [← Finset.card_image_of_injective U (Prod.mk_left_injective w),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        obtain ⟨u₁, hu₁, h1⟩ := Finset.mem_image.mp hp1
        obtain ⟨u₂, _, h2⟩ := Finset.mem_image.mp hp2
        rw [(Prod.mk.inj (h1.trans h2.symm)).2] at hu₁; exact hw_not_U hu₁)]
    have hwx_adj : H.Adj x w := (mem_neighborFinset _ _ _).mp hwx
    refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;>
      refine Finset.image_subset_iff.mpr fun u hu ↦ ?_
    · exact hmem_nonAdj hwx_adj (hUx u hu).1 (fun h ↦ hw_not_U (h ▸ hu)) (hUx u hu).2
    · exact hmem_nonAdj (hUx u hu).1 hwx_adj (fun h ↦ hw_not_U (h.symm ▸ hu))
        fun h ↦ (hUx u hu).2 h.symm
  have hnonAdj_x := hnonAdj_card x; omega
/-- **Source erratum counterexample (`k = 0`)**: at `k = 0` and `r = 3`, `3 * 0 ≤ 3` holds, yet
`Nat.choose 3 2 - 0 = 3 ∈ rcSpectrum 3`, witnessed by `K_4 = (⊤ : SimpleGraph (Fin 4))`. -/
theorem rcConst_k_zero_counterexample : Nat.choose 3 2 - 0 ∈ rcSpectrum 3 :=
  ⟨4, (⊤ : SimpleGraph (Fin 4)), by omega, isRCConstant_top_fin 3⟩
private lemma floor_large_ge_twelve {b : ℕ} (hb : 101 ≤ b) :
    12 ≤ ⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊ := by
  have hbR : (101 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
  rw [rpow_three_halves_eq_mul_sqrt (b : ℝ) hb0]
  have hsq : (10 * (b : ℝ) * Real.sqrt (b : ℝ)) ^ 2 ≤ ((b : ℝ) ^ 2 - 48) ^ 2 := by
    rw [show (10 * (b : ℝ) * Real.sqrt (b : ℝ)) ^ 2 = 100 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) ^ 2 by
      ring, Real.sq_sqrt hb0]; nlinarith
  have : 0 ≤ 10 * (b : ℝ) * Real.sqrt (b : ℝ) := by positivity
  have : 0 ≤ (b : ℝ) ^ 2 - 48 := by nlinarith
  rw [Nat.le_floor_iff (by nlinarith)]; nlinarith
private lemma rpow_three_halves_mono_bound {b j : ℕ} (hb : 101 ≤ b)
    (hj : j ≤ ⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊) :
    let M₁ := ⌊(b : ℝ) ^ 2 / 2 - 5 * (b : ℝ) ^ ((3 : ℝ) / 2)⌋₊
    2 * j ≤ M₁ ∧ ((M₁ - 2 * j : ℕ) : ℝ) ≤
        ((b + j : ℕ) : ℝ) ^ 2 / 2 - 5 * ((b + j : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  intro M₁; have hk_nonneg : 0 ≤ ((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4 := by
    have := floor_large_ge_twelve hb
    by_contra hneg; push Not at hneg; rw [Nat.floor_of_nonpos hneg.le] at this; omega
  have hjR := (Nat.le_floor_iff hk_nonneg).mp hj
  have h2j_le_M₁ : 2 * j ≤ M₁ := by rw [Nat.le_floor_iff (by linarith)]; push_cast; linarith
  refine ⟨h2j_le_M₁, ?_⟩
  have hM₁_le : (M₁ : ℝ) ≤ (b : ℝ) ^ 2 / 2 - 5 * (b : ℝ) ^ ((3 : ℝ) / 2) :=
    Nat.floor_le (show 0 ≤ (b : ℝ) ^ 2 / 2 - 5 * (b : ℝ) ^ ((3 : ℝ) / 2) by linarith)
  have hbR : (101 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
  rw [rpow_three_halves_eq_mul_sqrt (b : ℝ) hb0] at hjR hM₁_le
  rw [Nat.cast_sub h2j_le_M₁, rpow_three_halves_eq_mul_sqrt _ (Nat.cast_nonneg _)]
  set sb := Real.sqrt (b : ℝ); set sbj := Real.sqrt ((b + j : ℕ) : ℝ)
  change (j : ℝ) ≤ ((b : ℝ) ^ 2 - 10 * ((b : ℝ) * sb)) / 4 at hjR
  change (M₁ : ℝ) ≤ (b : ℝ) ^ 2 / 2 - 5 * ((b : ℝ) * sb) at hM₁_le
  have hsb10 : 10 ≤ sb := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt hb0
  have hsbj_sq : sbj ^ 2 = (b : ℝ) + (j : ℝ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (b + j))
  have hsbj_le : sbj ≤ sb + (j : ℝ) / 20 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ sb + (j : ℝ) / 20)]
    exact Real.sqrt_le_sqrt (by push_cast; nlinarith)
  have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; have : 0 ≤ sbj := Real.sqrt_nonneg _
  push_cast at hM₁_le ⊢
  have h1 : 5 * ((b : ℝ) + (j : ℝ)) * sbj ≤ 5 * ((b : ℝ) + (j : ℝ)) * (sb + (j : ℝ) / 20) := by
    nlinarith
  have h2a : 5 * sb ≤ 3 / 4 * (b : ℝ) := by nlinarith
  have h2 : 5 * (j : ℝ) * sb ≤ 3 / 4 * (b : ℝ) * (j : ℝ) := by nlinarith
  have hid : ((b : ℝ) + (j : ℝ)) ^ 2 / 2 - 5 * ((b : ℝ) + (j : ℝ)) * (sb + (j : ℝ) / 20) =
      (b : ℝ) ^ 2 / 2 - 5 * (b : ℝ) * sb + (3 / 4 * (b : ℝ) * (j : ℝ) - 5 * (j : ℝ) * sb) +
        (j : ℝ) ^ 2 / 4 := by ring
  linarith [sq_nonneg (j : ℝ)]
private lemma bipartite_sum_two_mul {b : ℕ} (hb : 3 ≤ b) :
    ∑ j : Fin ((b - 2) + 1), 2 * j.val = (b - 1) * (b - 2) := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i), Finset.sum_range_id]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp
    (by simpa [show b - 1 - 1 = b - 2 by omega] using Nat.even_mul_pred_self (b - 1))
  rw [show (b - 2) + 1 - 1 = b - 2 by omega, show (b - 2) + 1 = b - 1 by omega]; omega
private def bipartiteShift (b : ℕ) (hb : 3 ≤ b) (d : Fin ((b - 1) * (b - 2))) : Fin ((b - 2) + 1) :=
  ((finSigmaFinEquiv.trans (finCongr (bipartite_sum_two_mul hb))).symm d).1
private noncomputable def completeBipartiteFactorColoring (b : ℕ) (hb : 3 ≤ b) :
    (completeBipartiteGraph (Fin ((b - 1) * (b - 2)))
      (Fin ((b - 1) * (b - 2)))).EdgeLabeling (Fin ((b - 2) + 1)) :=
  EdgeLabeling.mk (fun u v _ ↦ match u, v with
    | Sum.inl x, Sum.inr y => bipartiteShift b hb (y - x)
    | Sum.inr y, Sum.inl x => bipartiteShift b hb (y - x)
    | _, _ => ⟨0, by omega⟩) fun u v _ ↦ by cases u <;> cases v <;> rfl
private lemma completeBipartiteGraph_not_triangle (α β : Type*) (v a b : α ⊕ β)
    (hva : (completeBipartiteGraph α β).Adj v a) (hvb : (completeBipartiteGraph α β).Adj v b) :
    ¬ (completeBipartiteGraph α β).Adj a b := by
  cases v <;> cases a <;> cases b <;> simp [completeBipartiteGraph_adj] at hva hvb ⊢
private lemma completeBipartiteFactorColoring_counts (b : ℕ) (hb : 3 ≤ b) :
    let n := (b - 1) * (b - 2); let C := completeBipartiteFactorColoring b hb
    ∀ (v : Fin n ⊕ Fin n) (j : Fin ((b - 2) + 1)),
      colorDeg C j v = 2 * j.val ∧ colorClosedNeighEdges C j v = 2 * j.val := by
  classical
  intro n C v j; have : NeZero n := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  let e := finSigmaFinEquiv.trans (finCongr (bipartite_sum_two_mul hb))
  have hshift_card :
      #(Finset.univ.filter fun d : Fin n ↦ bipartiteShift b hb d = j) = 2 * j.val := by
    rw [← Fintype.card_fin (2 * j.val), ← Finset.card_univ]; symm
    refine Finset.card_bij (fun (k : Fin (2 * j.val)) _ ↦ e ⟨j, k⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bipartiteShift, e]⟩)
      (fun k₁ _ k₂ _ hk ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hk)).2) fun d hd ↦ by
        obtain ⟨⟨i, k⟩, hik⟩ := e.surjective d
        have hd' := (Finset.mem_filter.mp hd).2; dsimp only [bipartiteShift] at hd'
        change (e.symm d).1 = j at hd'; rw [← hik, e.symm_apply_apply] at hd'
        subst hd'; exact ⟨k, Finset.mem_univ _, hik⟩
  have hside : ∀ (g : Fin n ≃ Fin n) (emb : Fin n → Fin n ⊕ Fin n) (proj : Fin n ⊕ Fin n → Fin n),
      (∀ z, proj (emb z) = z) →
      (∀ w, (C.labelGraph j).Adj v w ↔ ∃ z, emb z = w ∧ bipartiteShift b hb (g z) = j) →
      colorDeg C j v = 2 * j.val := fun g emb proj hproj hadj_iff ↦ by
    rw [colorDeg_eq_degree, ← card_neighborFinset_eq_degree, ← hshift_card]; symm
    refine Finset.card_bij (fun (d : Fin n) _ ↦ emb (g.symm d))
      (fun d hd ↦ (mem_neighborFinset _ _ _).mpr
        ((hadj_iff _).mpr ⟨g.symm d, rfl, by simpa using (Finset.mem_filter.mp hd).2⟩))
      (fun d₁ _ d₂ _ h ↦ g.symm.injective (by simpa [hproj] using congr_arg proj h))
      fun w hw ↦ by
        obtain ⟨z, rfl, hz⟩ := (hadj_iff w).mp ((mem_neighborFinset _ _ _).mp hw)
        exact ⟨g z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, by simp⟩
  have hget : ∀ u v h, C.get u v h = match u, v with
      | Sum.inl x, Sum.inr y => bipartiteShift b hb (y - x)
      | Sum.inr y, Sum.inl x => bipartiteShift b hb (y - x)
      | _, _ => ⟨0, by omega⟩ := fun u v h ↦ EdgeLabeling.get_mk _ _ u v h
  have hdeg : colorDeg C j v = 2 * j.val := by cases v with
    | inl x =>
      exact hside (Equiv.subRight x) Sum.inr (Sum.elim (fun _ ↦ 0) id) (fun _ ↦ rfl) fun w ↦ by
        cases w with
        | inl x' => simp [EdgeLabeling.labelGraph_adj]
        | inr y =>
          simp [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, hget]
    | inr y =>
      exact hside (Equiv.subLeft y) Sum.inl (Sum.elim id (fun _ ↦ 0)) (fun _ ↦ rfl) fun w ↦ by
        cases w with
        | inl x =>
          simp [EdgeLabeling.labelGraph_adj, ← EdgeLabeling.get_eq, hget]
        | inr y' => simp [EdgeLabeling.labelGraph_adj]
  refine ⟨hdeg, ?_⟩
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, hdeg, colorOpenNeighEdges_eq_card_filter,
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun edge hedge endpoints ↦ ?_),
    Nat.zero_add]
  refine Sym2.ind (fun a b hedge endpoints ↦ ?_) edge hedge endpoints
  simp only [mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge endpoints
  exact completeBipartiteGraph_not_triangle _ _ v a b endpoints.1 endpoints.2
    (C.labelGraph_le hedge)
private theorem isFlipSequence_of_rcSpectrum_interval {b m M₁ k : ℕ} (hb1 : 1 ≤ b) (hk : 2 ≤ k)
    (f : Fin k → Fin (m + 1)) (hf : StrictMono f)
    (hspec : ∀ j : Fin (m + 1), 2 * j.val ≤ M₁ ∧ M₁ - 2 * j.val ∈ rcSpectrum (b + j.val)) :
    IsFlipSequence (fun j : Fin k ↦ b + (f j).val) := by
  classical
  choose n H hn_pos hH_rc using fun j ↦ (hspec j).2
  have : ∀ j : Fin (m + 1), Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, hn_pos j⟩⟩
  exact isFlipSequence_of_piBoxProd_subseq (fun j ↦ EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl)
    hk f hf (fun j ↦ triangleColorClosed_const (H j) j _) (d := fun c ↦ b + c.val)
    (e := fun c ↦ b + M₁ - c.val) (fun {i j} hij ↦ Nat.add_lt_add_left (Fin.lt_def.mp hij) b)
    (fun v c ↦ (piBoxProd_rcConstant_counts hH_rc v c).1)
    (fun v c ↦ by have h2c := (hspec c).1; rw [(piBoxProd_rcConstant_counts hH_rc v c).2]; omega)
    (fun j ↦ by omega) (fun {i j} hij ↦ by have := hf hij; have h2j := (hspec (f j)).1; omega)
private theorem isFlipSequence_large_subseq {b k : ℕ} (hb : 101 ≤ b) (hk : 2 ≤ k)
    (f : Fin k → Fin (⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊ + 1))
    (hf : StrictMono f) : IsFlipSequence (fun j : Fin k ↦ b + (f j).val) :=
  isFlipSequence_of_rcSpectrum_interval (by omega) hk f hf fun j ↦
    have hbnd := rpow_three_halves_mono_bound hb (Nat.le_of_lt_succ j.isLt)
    ⟨hbnd.1, rcConst_exists_mem hbnd.2⟩
private abbrev SmallFactorVert (b : ℕ) : Option (Fin ((b - 2) + 1)) → Type
  | none => Fin ((b - 1) * (b - 2)) ⊕ Fin ((b - 1) * (b - 2))
  | some j => Fin (b + 1 - j.val)
private instance instFintypeSmallFactorVert (b : ℕ) (i : Option (Fin ((b - 2) + 1))) :
    Fintype (SmallFactorVert b i) := by cases i <;> dsimp [SmallFactorVert] <;> infer_instance
private theorem isFlipSequence_small_subseq {b k : ℕ} (hb : 3 ≤ b) (hk : 2 ≤ k)
    (f : Fin k → Fin ((b - 2) + 1)) (hf : StrictMono f) :
    IsFlipSequence (fun j : Fin k ↦ b + (f j).val) := by
  classical
  let n := (b - 1) * (b - 2); have hn_pos : 0 < n := Nat.mul_pos (by omega) (by omega)
  have : ∀ i, Nonempty (SmallFactorVert b i) := fun i ↦ by
    cases i with | none => exact ⟨Sum.inl ⟨0, hn_pos⟩⟩ | some j => exact ⟨⟨0, by omega⟩⟩
  let F : ∀ i, SimpleGraph (SmallFactorVert b i)
    | none => completeBipartiteGraph (Fin n) (Fin n)
    | some j => (⊤ : SimpleGraph (Fin (b + 1 - j.val)))
  let C : ∀ i, (F i).EdgeLabeling (Fin ((b - 2) + 1))
    | none => completeBipartiteFactorColoring b hb
    | some j => EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl
  have hlg_some : ∀ i c : Fin ((b - 2) + 1),
      (C (some i)).labelGraph c = if i = c then (⊤ : SimpleGraph (Fin (b + 1 - i.val))) else ⊥ :=
    fun i c ↦ by
      ext x y; split_ifs with h
      · subst h; simp only [C, EdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨h', _⟩ ↦ h', fun h' ↦ ⟨h', rfl⟩⟩
      · simp only [C, EdgeLabeling.labelGraph_adj, bot_adj]; exact ⟨fun ⟨_, h'⟩ ↦ h h', False.elim⟩
  refine isFlipSequence_of_piBoxProd_subseq C hk f hf
    (fun i ↦ match i with
      | none => triangleColorClosed_of_triangleFree (completeBipartiteGraph_not_triangle _ _) _ _
      | some j => triangleColorClosed_const (F (some j)) j _)
    (d := fun c ↦ b + c.val) (e := fun c ↦ 2 * c.val + Nat.choose (b + 1 - c.val) 2)
    (fun {i j} hij ↦ Nat.add_lt_add_left (Fin.lt_def.mp hij) b) ?_ ?_ (fun j ↦ by omega) ?_
  · intro v c; rw [colorDeg_piBoxProdEdgeLabeling, Fintype.sum_option,
      Finset.sum_eq_single c (fun i _ hic ↦ by simp [colorDeg_def, hlg_some i c, hic]) (by simp)]
    have hdeg_k : colorDeg (C (some c)) c (v (some c)) = b - c.val := by
      have htop : (C (some c)).labelGraph c = (⊤ : SimpleGraph (Fin (b + 1 - c.val))) := by
        simpa [F] using hlg_some c c
      rw [colorDeg_def, htop, SimpleGraph.ncard_neighborSet, ← card_neighborFinset_eq_degree,
        show (⊤ : SimpleGraph (Fin (b + 1 - c.val))).neighborFinset (v (some c)) =
          Finset.univ.erase (v (some c)) by ext u; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    dsimp only [C]; rw [(completeBipartiteFactorColoring_counts b hb (v none) c).1, hdeg_k]; omega
  · intro v c; rw [colorClosedNeighEdges_piBoxProdEdgeLabeling, Fintype.sum_option,
      Finset.sum_eq_single c (fun i _ hic ↦ by simp [colorClosedNeighEdges_def, hlg_some i c, hic])
        (by simp)]
    have hcl_k : colorClosedNeighEdges (C (some c)) c (v (some c)) =
        Nat.choose (b + 1 - c.val) 2 := by
      rw [colorClosedNeighEdges_eq_closedNeighEdgeCount _ c _ (by simpa [F] using hlg_some c c)]
      exact closedNeighEdgeCount_top_fin (b + 1 - c.val) (v (some c))
    dsimp only [C]; rw [(completeBipartiteFactorColoring_counts b hb (v none) c).2, hcl_k]
  · intro i j hij
    have hstep : ∀ x : ℕ, x + 1 < b - 1 →
        2 * (x + 1) + Nat.choose (b + 1 - (x + 1)) 2 < 2 * x + Nat.choose (b + 1 - x) 2 :=
      fun x hlt ↦ by
        rw [show b + 1 - x = (b - x) + 1 by omega, show b + 1 - (x + 1) = b - x by omega,
          Nat.choose_succ_succ]; simp; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hf hij)
    have hall : ∀ d : ℕ, (f i).val + 1 + d < b - 1 →
        2 * ((f i).val + 1 + d) + Nat.choose (b + 1 - ((f i).val + 1 + d)) 2 <
          2 * (f i).val + Nat.choose (b + 1 - (f i).val) 2 :=
      Nat.rec (fun hlt ↦ hstep _ hlt) fun d ih hlt ↦ lt_trans (hstep _ hlt) (ih (by omega))
    rw [hd]; exact hall d (by have := (f j).isLt; omega)
/-- **Theorem 5.2(i)** (`intervalFlippingThm`, `sections/section5.tex`, lines 41, 47–50). -/
theorem intervalFlippingThm_i {b : ℕ} (hb : 101 ≤ b) :
    IsFlippingInterval b ⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊ :=
  ⟨by have := floor_large_ge_twelve hb; omega,
    isFlipSequence_large_subseq hb (by have := floor_large_ge_twelve hb; omega) id strictMono_id⟩
/-- **Theorem 5.2(ii)** (`intervalFlippingThm`, `sections/section5.tex`, lines 42, 52–59). -/
theorem intervalFlippingThm_ii {b : ℕ} (hb : 3 ≤ b) : IsFlippingInterval b (b - 2) :=
  ⟨by omega, isFlipSequence_small_subseq hb (by omega) id strictMono_id⟩
/-- **Theorem 5.2** (`intervalFlippingThm`, `sections/section5.tex`, lines 38–44). -/
theorem intervalFlippingThm {b : ℕ} :
    (101 ≤ b → IsFlippingInterval b ⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊) ∧
    (3 ≤ b → IsFlippingInterval b (b - 2)) := ⟨intervalFlippingThm_i, intervalFlippingThm_ii⟩
/-- **Corollary 5.3** (`sufficientKFlip`, `sections/section5.tex`, lines 64–71):
if `2 ≤ k` and `3 ≤ a 0 < ... < a (k - 1)` satisfies `a (k - 1) ≤ 2 * a 0 - 2` or
`a (k - 1) ≤ a 0 + ((a 0) ^ 2 - 10 * (a 0) ^ (3 / 2)) / 4`, then `a` is a `k`-flip sequence. -/
theorem sufficientKFlip {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha0 : 3 ≤ a ⟨0, by omega⟩)
    (hmono : StrictMono a) (hub : a ⟨k - 1, by omega⟩ ≤ 2 * a ⟨0, by omega⟩ - 2 ∨
      (a ⟨k - 1, by omega⟩ : ℝ) ≤ (a ⟨0, by omega⟩ : ℝ) +
        ((a ⟨0, by omega⟩ : ℝ) ^ 2 - 10 * (a ⟨0, by omega⟩ : ℝ) ^ ((3 : ℝ) / 2)) / 4) :
    IsFlipSequence a := by
  let b := a ⟨0, by omega⟩
  have ha_ge : ∀ j, b ≤ a j := fun j ↦ hmono.monotone (Fin.le_def.mpr (by simp))
  have ha_le : ∀ j, a j ≤ a ⟨k - 1, by omega⟩ :=
    fun j ↦ hmono.monotone (Fin.le_def.mpr (by simp; omega))
  have hreidx : ∀ M : ℕ, a ⟨k - 1, by omega⟩ - b ≤ M →
      ∃ (f : Fin k → Fin (M + 1)), StrictMono f ∧ (fun j : Fin k ↦ b + (f j).val) = a :=
    fun M hM ↦ ⟨fun j ↦ ⟨a j - b, by have := ha_ge j; have := ha_le j; omega⟩,
      fun i j hij ↦ by simp only [Fin.lt_def]; have := hmono hij; have := ha_ge i; omega,
      by ext j; dsimp; have := ha_ge j; omega⟩
  rcases hub with hsmall | hlarge
  · obtain ⟨f, hf, hfun⟩ := hreidx (b - 2) (by dsimp [b] at hsmall ⊢; omega)
    rw [← hfun]; exact isFlipSequence_small_subseq ha0 hk f hf
  · have hlt0 : (⟨0, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
    have h1 : (1 : ℝ) ≤ (a ⟨k - 1, by omega⟩ : ℝ) - (b : ℝ) := by
      rw [← Nat.cast_sub (ha_ge ⟨k - 1, by omega⟩)]
      exact_mod_cast (by have := hmono hlt0; omega : 1 ≤ a ⟨k - 1, by omega⟩ - b)
    have hdiff_real : (1 : ℝ) ≤ (((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4) := by linarith
    have hdiff_le_m :
        a ⟨k - 1, by omega⟩ - b ≤ ⌊((b : ℝ) ^ 2 - 10 * (b : ℝ) ^ ((3 : ℝ) / 2)) / 4⌋₊ := by
      rw [Nat.le_floor_iff (by linarith), Nat.cast_sub (ha_ge ⟨k - 1, by omega⟩)]; linarith
    have hb101 : 101 ≤ b := by
      by_contra hle; push Not at hle; have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hb_le : (b : ℝ) ≤ 100 := by exact_mod_cast (by omega : b ≤ 100)
      have hsq : Real.sqrt (b : ℝ) ≤ 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by linarith)
      have hsb := Real.sq_sqrt hb0; rw [rpow_three_halves_eq_mul_sqrt (b : ℝ) hb0] at hdiff_real
      nlinarith [Real.sqrt_nonneg (b : ℝ)]
    obtain ⟨f, hf, hfun⟩ := hreidx _ hdiff_le_m
    rw [← hfun]; exact isFlipSequence_large_subseq hb101 hk f hf
/-- **Section 5 closing observation** (`sections/section5.tex`, lines 73–74):
given `(r_j, m_j - r_j)`-constant graphs `H_j` (`r_j ≤ m_j`), their coloured box product
`□_{j=1}^k H_j` satisfies `colorDeg C j v = r_j` and `colorClosedNeighEdges C j v = m_j`. -/
theorem exists_edgeColoring_of_isRCConstant {k : ℕ} {r m : Fin k → ℕ}
    (hrm : ∀ j : Fin k, r j ≤ m j) (hspec : ∀ j : Fin k, m j - r j ∈ rcSpectrum (r j)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin k)), 0 < n ∧
      ∀ (v : Fin n) (j : Fin k), colorDeg C j v = r j ∧ colorClosedNeighEdges C j v = m j := by
  classical
  choose n H hn_pos hH_rc using hspec
  let C : ∀ j, (H j).EdgeLabeling (Fin k) := fun j ↦ EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl
  let Cprod := piBoxProdEdgeLabeling C; let e := Fintype.equivFin (∀ j : Fin k, Fin (n j))
  let G' := (piBoxProd H).comap e.symm
  let C' : G'.EdgeLabeling (Fin k) :=
    EdgeLabeling.mk (fun x y h ↦ Cprod.get (e.symm x) (e.symm y) h)
      fun x y h ↦ Cprod.get_comm (e.symm x) (e.symm y) h.symm
  let φ : ∀ j : Fin k, Cprod.labelGraph j ≃g C'.labelGraph j := fun _ ↦
    { toEquiv := e, map_rel_iff' := fun {a b} ↦ by
        simp only [EdgeLabeling.labelGraph_adj, G', comap_adj, ← EdgeLabeling.get_eq,
          C', EdgeLabeling.get_mk, e.symm_apply_apply] }
  have hdeg : ∀ w j, colorDeg C' j w = colorDeg Cprod j (e.symm w) := fun w j ↦ by
    rw [colorDeg_eq_degree, colorDeg_eq_degree, ← (φ j).degree_eq (e.symm w)]
    have hφ : (φ j) (e.symm w) = w := e.apply_symm_apply w
    rw [hφ]
  refine ⟨Fintype.card (∀ j : Fin k, Fin (n j)), G', C',
    Fintype.card_pos_iff.mpr ⟨fun j ↦ ⟨0, hn_pos j⟩⟩, fun w j ↦
      ⟨(hdeg w j).trans (piBoxProd_rcConstant_counts hH_rc (e.symm w) j).1, ?_⟩⟩
  rw [colorClosedNeighEdges_eq_open_add_colorDeg, hdeg, ← Nat.add_sub_of_le (hrm j),
    ← (piBoxProd_rcConstant_counts hH_rc (e.symm w) j).2,
    colorClosedNeighEdges_eq_open_add_colorDeg, Nat.add_right_cancel_iff]
  have hmem : ∀ edge, edge ∈ (C'.labelGraph j).edgeFinset ↔ Sym2.map e.symm edge ∈
      (Cprod.labelGraph j).edgeFinset := Sym2.ind fun x y ↦ by
    simp only [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]; exact ((φ j).symm.map_rel_iff).symm
  rw [colorOpenNeighEdges_eq_card_filter, colorOpenNeighEdges_eq_card_filter]
  refine Finset.card_bij (fun edge _ ↦ Sym2.map e.symm edge)
    (Sym2.ind fun x y hedge ↦ by
      simp only [mem_filter, Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge ⊢
      exact ⟨(hmem _).mp hedge.1, hedge.2.1, hedge.2.2⟩)
    (fun _ _ _ _ h ↦ Sym2.map.injective e.symm.injective h)
    fun edge hedge ↦ ⟨Sym2.map e edge, Sym2.ind (fun x y hedge ↦ by
      simp only [mem_filter, Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge ⊢
      exact ⟨(hmem _).mpr (by simpa [Sym2.map_mk] using hedge.1),
        by simpa [G'] using hedge.2.1, by simpa [G'] using hedge.2.2⟩)
      edge hedge, Sym2.ind (fun _ _ ↦ by simp) edge⟩
end Papers.arxiv_2312_08777
