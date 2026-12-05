module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v1, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Degree-Growth Criterion and Unbounded Functionality of Hypercubes

Formalization of the first half of Section 4 of Clément Dallard, Vadim Lozin,
Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection graphs*
(`arXiv:2301.09493v1`), establishing the general degree-growth criterion for unbounded functionality
in $K_{2,p}$-free triangle-free graph classes and unbounded functionality on the hereditary closure
$\mathcal{Q}$ of hypercubes.

## Main declarations

- **General unbounded-functionality criterion**:
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_of_k2pFree_triangleFree_seq`,
  `Papers.arxiv_2301_09493.isLittleO_natCast_of_mul_le`.
- **Hereditary closure of hypercubes ($\mathcal{Q}$)**:
  `Papers.arxiv_2301_09493.hypercubeClosureClass`,
  `Papers.arxiv_2301_09493.hypercubeClosureClass_def`,
  `Papers.arxiv_2301_09493.hypercubeClosureClass_apply`,
  `Papers.arxiv_2301_09493.isHereditaryGraphClass_hypercubeClosureClass`,
  `Papers.arxiv_2301_09493.cliqueFree_three_hypercubeGraph`,
  `Papers.arxiv_2301_09493.isInducedSubgraphFree_completeBipartiteGraph_two_three_hypercubeGraph`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_hypercubeClosureClass`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (,
lines 238–282):
-  (Lemma 4.1, lines 244–268):
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_of_k2pFree_triangleFree_seq`.
- Unlabelled Corollary on $\mathcal{Q}$ (Corollary 4.2, lines 271–281):
  `Papers.arxiv_2301_09493.hypercubeClosureClass`,
  `Papers.arxiv_2301_09493.isHereditaryGraphClass_hypercubeClosureClass`,
  `Papers.arxiv_2301_09493.cliqueFree_three_hypercubeGraph`,
  `Papers.arxiv_2301_09493.isInducedSubgraphFree_completeBipartiteGraph_two_three_hypercubeGraph`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_hypercubeClosureClass`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. General Degree-Growth Criterion for Unbounded Functionality -/

section DegreeCriterion

private lemma card_commonNeighbors_le_sub_one_of_k2pFree_triangleFree {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] {p : ℕ} (hp : 2 ≤ p)
    (hK2p : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin p)))
    (htri : G.CliqueFree 3) {x v : W} (hvx : v ≠ x) :
    #(G.neighborFinset x ∩ G.neighborFinset v) ≤ p - 1 := by
  by_cases hadj : G.Adj x v
  · have hempty : G.neighborFinset x ∩ G.neighborFinset v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
        exact htri {x, v, z} (is3Clique_triple_iff.mpr ⟨hadj, hz.1, hz.2⟩)
    simp [hempty]
  · by_contra! hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
      (s := G.neighborFinset x ∩ G.neighborFinset v) (by omega : p ≤ _)
    let eS : Fin p ≃ S := (Fintype.equivOfCardEq (by simp [hS_card])).symm
    have heS_adj : ∀ j : Fin p, G.Adj x (eS j).1 ∧ G.Adj v (eS j).1 := fun j ↦ by
      simpa [Finset.mem_inter, mem_neighborFinset] using hS_sub (eS j).2
    let fFun : Fin 2 ⊕ Fin p → W := Sum.elim (fun i ↦ if i = 0 then x else v) (fun j ↦ (eS j).1)
    have hf_inj : Function.Injective fFun := by
      rintro (i₁ | j₁) (i₂ | j₂) heq
      · fin_cases i₁ <;> fin_cases i₂
        exacts [rfl, absurd heq hvx.symm, absurd heq hvx, rfl]
      · fin_cases i₁
        exacts [absurd heq (G.ne_of_adj (heS_adj j₂).1), absurd heq (G.ne_of_adj (heS_adj j₂).2)]
      · fin_cases i₂
        exacts [absurd heq.symm (G.ne_of_adj (heS_adj j₁).1),
          absurd heq.symm (G.ne_of_adj (heS_adj j₁).2)]
      · exact congrArg Sum.inr (eS.injective (Subtype.ext heq))
    let emb : completeBipartiteGraph (Fin 2) (Fin p) ↪g G :=
      { toEmbedding := ⟨fFun, hf_inj⟩
        map_rel_iff' := by
          rintro (i₁ | j₁) (i₂ | j₂)
          · refine iff_of_false ?_ (by simp)
            dsimp only [Function.Embedding.coeFn_mk, fFun, Sum.elim_inl]
            fin_cases i₁ <;> fin_cases i₂
            exacts [G.irrefl, hadj, fun h ↦ hadj h.symm, G.irrefl]
          · refine iff_of_true ?_ (Or.inl ⟨rfl, rfl⟩)
            dsimp only [Function.Embedding.coeFn_mk, fFun, Sum.elim_inl, Sum.elim_inr]
            fin_cases i₁
            exacts [(heS_adj j₂).1, (heS_adj j₂).2]
          · refine iff_of_true ?_ (Or.inr ⟨rfl, rfl⟩)
            dsimp only [Function.Embedding.coeFn_mk, fFun, Sum.elim_inl, Sum.elim_inr]
            fin_cases i₂
            exacts [(heS_adj j₁).1.symm, (heS_adj j₁).2.symm]
          · exact iff_of_false (fun hjj ↦ htri {x, (eS j₁).1, (eS j₂).1}
              (is3Clique_triple_iff.mpr ⟨(heS_adj j₁).1, (heS_adj j₂).1, hjj⟩)) (by simp) }
    exact ((isInducedSubgraphFree_iff _ _).mp hK2p).false emb

/-- Any graph class `X` of $K_{2,p}$-free ($p \ge 2$) triangle-free finite graphs that contains a
sequence $(G_n)_{n \in \mathbb{N}}$ of graphs of strictly increasing order $g(n) = |V(G_n)|$ with
$\delta(G_n) \to \infty$ and $\Delta(G_n) = o(g(n))$ has unbounded functionality. -/
theorem hasUnboundedFunctionality_of_k2pFree_triangleFree_seq {p : ℕ} (hp : 2 ≤ p)
    {X : GraphClass}
    (hK2p : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
      X G → G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin p)))
    (htri : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), X G → G.CliqueFree 3)
    {g : ℕ → ℕ} (hg : StrictMono g)
    {V : ℕ → Type} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    [∀ n, DecidableRel (G n).Adj]
    (hGX : ∀ n, X (G n)) (hcard : ∀ n, Fintype.card (V n) = g n)
    (ha : Filter.Tendsto (fun n ↦ (G n).minDegree) Filter.atTop Filter.atTop)
    (hb : (fun n ↦ ((G n).maxDegree : ℝ)) =o[Filter.atTop] (fun n ↦ (g n : ℝ))) :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedFunctionality X := by
  rw [PaperLib.SimpleGraph.GraphClass.hasUnboundedFunctionality_iff_not_hasBoundedFunctionality,
    PaperLib.SimpleGraph.GraphClass.hasBoundedFunctionality_def]
  rintro ⟨k, hk⟩
  have ev₁ := (Filter.tendsto_atTop.mp ha) (k * p + 1)
  have ev₂ := (Filter.tendsto_atTop.mp hg.tendsto_atTop) (2 * (k + 2))
  have ev₃ := hb.bound (by positivity : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)))
  obtain ⟨n, hmin, hg_large, hmax_real⟩ := (ev₁.and (ev₂.and ev₃)).exists
  rw [Real.norm_natCast, Real.norm_natCast] at hmax_real
  have hmax_mul : 2 * ((k : ℝ) + 1) * ((G n).maxDegree : ℝ) ≤ (g n : ℝ) := by
    calc 2 * ((k : ℝ) + 1) * ((G n).maxDegree : ℝ)
        ≤ 2 * ((k : ℝ) + 1) * (1 / (2 * ((k : ℝ) + 1)) * (g n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax_real (by positivity)
      _ = (g n : ℝ) := by field_simp
  have hg_real : 2 * ((k : ℝ) + 2) ≤ (g n : ℝ) := by exact_mod_cast hg_large
  have hmax_nat : (k + 1) * ((G n).maxDegree + 1) + 1 ≤ g n := by
    exact_mod_cast (show ((k : ℝ) + 1) * (((G n).maxDegree : ℝ) + 1) + 1 ≤ (g n : ℝ) by linarith)
  have : Nontrivial (V n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard n]; omega)
  have : DecidableEq (V n) := Classical.decEq (V n)
  obtain ⟨x, hx_le⟩ := exists_vertexFunctionality_le_functionality (G n)
  obtain ⟨y, hy⟩ := exists_isVertexFunctionOf_of_vertexFunctionality_le
    (hx_le.trans (hk (V n) (G n) (hGX n)))
  obtain ⟨hy_ne, hund⟩ := isVertexFunctionOf_iff_forall_undistinguished.mp hy
  let badU : Finset (V n) := Finset.univ.biUnion fun i : Fin k ↦
    insert (y i) ((G n).neighborFinset x ∩ (G n).neighborFinset (y i))
  have hbadU_card : #badU ≤ k * p := by
    calc #badU
        ≤ ∑ i : Fin k, #(insert (y i) ((G n).neighborFinset x ∩ (G n).neighborFinset (y i))) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, p := Finset.sum_le_sum fun i _ ↦ by
          have hci := card_commonNeighbors_le_sub_one_of_k2pFree_triangleFree hp
            (hK2p (G n) (hGX n)) (htri (G n) (hGX n)) (hy_ne i)
          have hins := Finset.card_insert_le (y i)
            ((G n).neighborFinset x ∩ (G n).neighborFinset (y i))
          omega
      _ = k * p := by simp
  have hnx_card : k * p + 1 ≤ #((G n).neighborFinset x) := by
    rw [(G n).card_neighborFinset_eq_degree x]; exact hmin.trans ((G n).minDegree_le_degree x)
  have hu_nonempty : ((G n).neighborFinset x \ badU).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub; have := Finset.card_le_card hsub; omega
  obtain ⟨u, hu_mem⟩ := hu_nonempty
  rw [Finset.mem_sdiff, mem_neighborFinset] at hu_mem
  obtain ⟨hxu, hu_not_bad⟩ := hu_mem
  have hu_ne_x : u ≠ x := (G n).ne_of_adj hxu.symm
  have hu_ne_y : ∀ i : Fin k, u ≠ y i := by
    rintro i rfl
    exact hu_not_bad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self (y i) _⟩)
  have hu_nadj_y : ∀ i : Fin k, ¬ (G n).Adj u (y i) := fun i hadj ↦ hu_not_bad <|
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem <|
      Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxu,
        (mem_neighborFinset _ _ _).mpr hadj.symm⟩⟩
  let S : Finset (V n) := insert x (Finset.univ.image y)
  have hS_card : #S ≤ k + 1 := by
    calc #S ≤ #(Finset.univ.image y) + 1 := Finset.card_insert_le x _
      _ ≤ #(Finset.univ : Finset (Fin k)) + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = k + 1 := by simp
  let badW : Finset (V n) := S.biUnion fun z ↦ insert z ((G n).neighborFinset z)
  have hbadW_card : #badW < #(Finset.univ : Finset (V n)) := by
    calc #badW
        ≤ ∑ z ∈ S, #(insert z ((G n).neighborFinset z)) := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ S, ((G n).maxDegree + 1) := Finset.sum_le_sum fun z _ ↦ by
          calc #(insert z ((G n).neighborFinset z))
              ≤ #((G n).neighborFinset z) + 1 := Finset.card_insert_le z _
            _ = (G n).degree z + 1 := by rw [(G n).card_neighborFinset_eq_degree z]
            _ ≤ (G n).maxDegree + 1 := Nat.add_le_add_right ((G n).degree_le_maxDegree z) 1
      _ = #S * ((G n).maxDegree + 1) := by simp
      _ ≤ (k + 1) * ((G n).maxDegree + 1) := Nat.mul_le_mul_right _ hS_card
      _ < g n := by omega
      _ = #(Finset.univ : Finset (V n)) := by rw [Finset.card_univ, hcard n]
  have hw_nonempty : (Finset.univ \ badW).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun hsub ↦ not_le_of_gt hbadW_card (Finset.card_le_card hsub)
  obtain ⟨w, hw_mem⟩ := hw_nonempty
  have hw_not_bad : w ∉ badW := (Finset.mem_sdiff.mp hw_mem).2
  have hw_not_closed : ∀ z ∈ S, w ≠ z ∧ ¬ (G n).Adj z w := fun z hz ↦ by
    refine ⟨?_, fun hadj ↦ hw_not_bad (Finset.mem_biUnion.mpr
      ⟨z, hz, Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hadj)⟩)⟩
    rintro rfl; exact hw_not_bad (Finset.mem_biUnion.mpr ⟨w, hz, Finset.mem_insert_self w _⟩)
  have hw_x := hw_not_closed x (Finset.mem_insert_self x _)
  have hw_y : ∀ i : Fin k, w ≠ y i ∧ ¬ (G n).Adj w (y i) := fun i ↦ by
    have hyi := hw_not_closed (y i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ i)))
    exact ⟨hyi.1, fun hadj ↦ hyi.2 hadj.symm⟩
  exact hw_x.2 ((hund u w hu_ne_x hu_ne_y hw_x.1 (fun i ↦ (hw_y i).1)
    (fun i ↦ iff_of_false (hu_nadj_y i) (hw_y i).2)).mp hxu)

/-- If `(n + 1) * f n ≤ g n` eventually along `Filter.atTop`, then `(f n : ℝ) = o(g n : ℝ)` along
`Filter.atTop`. -/
theorem isLittleO_natCast_of_mul_le {f g : ℕ → ℕ}
    (hfg : ∀ᶠ n in Filter.atTop, (n + 1) * f n ≤ g n) :
    (fun n ↦ (f n : ℝ)) =o[Filter.atTop] (fun n ↦ (g n : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine (hfg.and (Filter.eventually_ge_atTop N)).mono fun n ⟨hn_le, hnN⟩ ↦ ?_
  rw [Real.norm_natCast, Real.norm_natCast]
  have hcN : 1 ≤ c * ((n : ℝ) + 1) := by
    have hlt : 1 / c < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hnN)
    linarith [(div_lt_iff₀ hc).mp hlt]
  have hcast : ((n : ℝ) + 1) * (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hn_le
  calc (f n : ℝ) = 1 * (f n : ℝ) := (one_mul _).symm
    _ ≤ (c * ((n : ℝ) + 1)) * (f n : ℝ) := mul_le_mul_of_nonneg_right hcN (Nat.cast_nonneg _)
    _ = c * (((n : ℝ) + 1) * (f n : ℝ)) := mul_assoc _ _ _
    _ ≤ c * (g n : ℝ) := mul_le_mul_of_nonneg_left hcast hc.le

end DegreeCriterion

/-! ### 2. Unbounded Functionality on the Hereditary Closure of Hypercubes ($\mathcal{Q}$) -/

section HypercubeClosure

/-- The hereditary closure $\mathcal{Q}$ of hypercube graphs: all simple graphs admitting an
induced graph embedding into `hypercubeGraph n` for some dimension `n : ℕ`. -/
def hypercubeClosureClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g hypercubeGraph n)
theorem hypercubeClosureClass_def :
    hypercubeClosureClass = fun ⦃_⦄ G ↦ ∃ n : ℕ, Nonempty (G ↪g hypercubeGraph n) := by rfl
@[simp, grind =] theorem hypercubeClosureClass_apply {V : Type} (G : SimpleGraph V) :
    hypercubeClosureClass G ↔ ∃ n : ℕ, Nonempty (G ↪g hypercubeGraph n) := by exact Iff.rfl

/-- The class `hypercubeClosureClass` ($\mathcal{Q}$) is a hereditary graph class. -/
theorem isHereditaryGraphClass_hypercubeClosureClass :
    IsHereditaryGraphClass hypercubeClosureClass := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.symm.toEmbedding.trans f⟩⟩,
    fun _ _ s ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨(Embedding.induce s).trans f⟩⟩⟩

/-- Every $n$-dimensional hypercube graph $Q_n$ is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_hypercubeGraph (n : ℕ) : (hypercubeGraph n).CliqueFree 3 :=
  (isBipartite_hypercubeGraph n).cliqueFree (by decide)

private lemma cliqueFree_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (hH : H.CliqueFree k) (f : G ↪g H) : G.CliqueFree k := fun s ⟨hcl, hcard⟩ ↦
  hH (s.map f.toEmbedding) ⟨fun _ ha _ hb hab ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact f.map_adj_iff.mpr (hcl hu hv fun h ↦ hab (congrArg f h)),
    (Finset.card_map f.toEmbedding).trans hcard⟩

private lemma ne_coord_of_adj_update_not_hypercubeGraph {n : ℕ} {x y : Fin n → Bool} {i : Fin n}
    (hxy : x ≠ y) (hadj : (hypercubeGraph n).Adj (Function.update x i (!x i)) y) :
    x i ≠ y i := by
  intro heq
  obtain ⟨k, _, hrest⟩ := hypercubeGraph_adj.mp hadj
  have hki : k = i := by
    by_contra hne_ki
    have hval := hrest i (Ne.symm hne_ki)
    simp only [Function.update_self, ← heq] at hval
    exact Bool.not_ne_self (x i) hval
  subst k
  refine hxy (funext fun j ↦ ?_)
  by_cases hji : j = i
  · exact hji ▸ heq
  · simpa [Function.update_of_ne hji] using hrest j hji

/-- Every $n$-dimensional hypercube graph $Q_n$ is induced-$K_{2,3}$-free: two distinct bitstrings
share at most two common neighbors in `hypercubeGraph n`. -/
theorem isInducedSubgraphFree_completeBipartiteGraph_two_three_hypercubeGraph (n : ℕ) :
    (hypercubeGraph n).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let x : Fin n → Bool := f (.inl 0)
  let y : Fin n → Bool := f (.inl 1)
  have hxy : x ≠ y := f.injective.ne (by decide)
  have hadj_x : ∀ r : Fin 3, (hypercubeGraph n).Adj x (f (.inr r)) := fun r ↦
    f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have hadj_y : ∀ r : Fin 3, (hypercubeGraph n).Adj (f (.inr r)) y := fun r ↦
    f.map_adj_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  choose idx hidx using fun r : Fin 3 ↦ hypercubeGraph_adj_iff_exists_update_not.mp (hadj_x r)
  have hidx_inj : Function.Injective idx := fun r₁ r₂ heq ↦ by
    have hzr : f (.inr r₁) = f (.inr r₂) := by rw [hidx r₁, hidx r₂, heq]
    exact Sum.inr_injective (f.injective hzr)
  have hdiff : ∀ r : Fin 3, x (idx r) ≠ y (idx r) := fun r ↦
    ne_coord_of_adj_update_not_hypercubeGraph hxy (hidx r ▸ hadj_y r)
  obtain ⟨k₀, _, hrest₀⟩ := hypercubeGraph_adj.mp (hidx 0 ▸ hadj_y 0)
  have htwo_choices : ∀ j : Fin n, x j ≠ y j → j = idx 0 ∨ j = k₀ := fun j hj ↦ by
    by_contra! hne
    have hval := hrest₀ j hne.2
    rw [Function.update_of_ne hne.1] at hval
    exact hj hval
  have h1 : idx 1 = k₀ := (htwo_choices (idx 1) (hdiff 1)).resolve_left (hidx_inj.ne (by decide))
  have h2 : idx 2 = k₀ := (htwo_choices (idx 2) (hdiff 2)).resolve_left (hidx_inj.ne (by decide))
  exact absurd (hidx_inj (h1.trans h2.symm)) (by decide)

private lemma mul_succ_le_two_pow : ∀ m : ℕ, (m + 6) * (m + 5) ≤ 2 ^ (m + 5)
  | 0 => by decide
  | m + 1 => by
    have ih := mul_succ_le_two_pow m
    calc (m + 1 + 6) * (m + 1 + 5) ≤ 2 * ((m + 6) * (m + 5)) := by nlinarith
      _ ≤ 2 * 2 ^ (m + 5) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1 + 5) := by ring

/-- The hereditary closure $\mathcal{Q}$ of hypercube graphs (`hypercubeClosureClass`) has
unbounded functionality. -/
theorem hasUnboundedFunctionality_hypercubeClosureClass :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedFunctionality hypercubeClosureClass := by
  refine hasUnboundedFunctionality_of_k2pFree_triangleFree_seq (p := 3) (by decide)
    (X := hypercubeClosureClass)
    (hK2p := fun _ _ _ ⟨m, ⟨f⟩⟩ ↦
      (isInducedSubgraphFree_completeBipartiteGraph_two_three_hypercubeGraph m).of_embedding f)
    (htri := fun _ _ _ ⟨m, ⟨f⟩⟩ ↦ cliqueFree_of_embedding (cliqueFree_three_hypercubeGraph m) f)
    (g := fun n ↦ 2 ^ n)
    (hg := fun _ _ hab ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) hab)
    (G := hypercubeGraph)
    (hGX := fun n ↦ ⟨n, ⟨Embedding.refl⟩⟩)
    (hcard := fun _ ↦ by simp)
    (ha := by simp only [minDegree_hypercubeGraph]; exact Filter.tendsto_id)
    (hb := ?_)
  simp only [maxDegree_hypercubeGraph]
  refine isLittleO_natCast_of_mul_le ((Filter.eventually_ge_atTop 5).mono fun n hn ↦ ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using mul_succ_le_two_pow m

end HypercubeClosure

end Papers.arxiv_2301_09493
