module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ZhaiShu
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ExtremalBounds
public import Papers.arxiv_2304_00716.ForbiddenDefs
public import Papers.arxiv_2304_00716.ForbiddenHT
public import Papers.arxiv_2304_00716.ForbiddenJL
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2304_00716.ExtremalPoly

/-!
# Spectral Window, Connectedness, and Local Structure Around $C_5$

This module exports the preliminary spectral bounds (Lin–Ning–Wu, Zhai–Shu, the $\beta(m)$
estimate, and the spectral window for extremal graphs), derives unconditional exclusions for odd
cycles $C_s$ ($s \ge 7$), $H_1..H_3$, $T_1..T_4$, $J_1..J_4$, and $L_1, L_2, L_4$, proves
connectedness of `nonIsolatedInduce G` for every spectral extremal graph, proves Claim 4.1
(shortest odd cycle $C_5$ is induced) and Claim 4.2 (distance at most $2$ to $S$ and at most one
vertex at distance $2$), (`arXiv:2304.00716v2`, under standard Lean axioms).

## Source correspondence

* Theorems 1.3–1.4 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 1.2, lines 332–376),
  Lemma 2.4 (Section 2.1, lines 641–644), and Section 3 spectral window (lines 842–856):
  `thm_lin_ning_wu`, `thm_zhai_shu`, `lem_beta_m_bounds`,
  `isSpectralExtremal_spectral_window`.
* Lemmas 3.1–3.5 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3, lines 871–1022):
  `lem_C5_no_odd_cycle_ge_seven`, `lem_H123`, `lem_T1234`, `lem_J1234`, `lem_L124`.
* Section 4 connectedness, Claim 4.1, and Claim 4.2
  (`2023-11-29-non-bipartite_triangle-free.tex`, lines 1041–1146):
  `nonIsolatedInduce_connected_of_isSpectralExtremal`, `claim_4_1_oddGirth_eq_five`,
  `claim_4_2_dist_le_two_and_at_most_one_dist_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix

/-! ### 1. Section 1–3 Spectral Bounds and Unconditional Forbidden Subgraphs -/

private lemma degree_nonIsolatedInduce_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : nonIsolatedSet G) : 0 < (nonIsolatedInduce G).degree u := by
  classical
  have hu : 0 < G.degree u.1 := (mem_nonIsolatedSet G u.1).mp u.2
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hu
  obtain ⟨v, hv⟩ := hu
  have hadj : G.Adj u.1 v := (G.mem_neighborFinset u.1 v).mp hv
  rw [← (nonIsolatedInduce G).card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨⟨v, mem_nonIsolatedSet_of_adj hadj.symm⟩,
    ((nonIsolatedInduce G).mem_neighborFinset u _).mpr hadj⟩

/-- **Lin–Ning–Wu Theorem (2021)**: every finite triangle-free non-bipartite simple graph `G`
satisfies `ρ(G) ≤ √(|E(G)| - 1)`, with equality iff `|E(G)| = 5` and
`nonIsolatedInduce G ≃g C_5`. -/
theorem thm_lin_ning_wu {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ Real.sqrt ((G.edgeFinset.card : ℝ) - 1) ∧
      (G.adjSpectralRadius = Real.sqrt ((G.edgeFinset.card : ℝ) - 1) ↔
        G.edgeFinset.card = 5 ∧ Nonempty (nonIsolatedInduce G ≃g SimpleGraph.cycleGraph 5)) := by
  refine ⟨hcf.adjSpectralRadius_le_sqrt_card_edgeFinset_sub_one hnb, ?_⟩
  have hcf' := (cliqueFree_nonIsolatedInduce_iff G (by decide : 2 ≤ 3)).mpr hcf
  have hnb' : ¬ (nonIsolatedInduce G).IsBipartite :=
    (not_congr (isBipartite_nonIsolatedInduce_iff G)).mpr hnb
  rw [← adjSpectralRadius_nonIsolatedInduce G, ← card_edgeFinset_nonIsolatedInduce G]
  exact hcf'.adjSpectralRadius_eq_sqrt_card_edgeFinset_sub_one_iff hnb'
    (degree_nonIsolatedInduce_pos G)

/-- **Zhai–Shu Theorem (2022)**: every finite triangle-free non-bipartite simple graph `G` satisfies
`ρ(G) ≤ β(|E(G)|)`, with equality iff `|E(G)|` is odd and
`nonIsolatedInduce G ≃g SK_{2, (|E(G)| - 1) / 2}`. -/
theorem thm_zhai_shu {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hnb : ¬ G.IsBipartite) :
    G.adjSpectralRadius ≤ SimpleGraph.zhaiShuBeta G.edgeFinset.card ∧
      (G.adjSpectralRadius = SimpleGraph.zhaiShuBeta G.edgeFinset.card ↔
        Odd G.edgeFinset.card ∧ Nonempty (nonIsolatedInduce G ≃g
          SimpleGraph.subdividedCompleteBipartite 2 ((G.edgeFinset.card - 1) / 2))) := by
  refine ⟨hcf.adjSpectralRadius_le_zhaiShuBeta hnb, ?_⟩
  have hcf' := (cliqueFree_nonIsolatedInduce_iff G (by decide : 2 ≤ 3)).mpr hcf
  have hnb' : ¬ (nonIsolatedInduce G).IsBipartite :=
    (not_congr (isBipartite_nonIsolatedInduce_iff G)).mpr hnb
  rw [← adjSpectralRadius_nonIsolatedInduce G, ← card_edgeFinset_nonIsolatedInduce G]
  exact hcf'.adjSpectralRadius_eq_zhaiShuBeta_iff hnb' (degree_nonIsolatedInduce_pos G)

/-- For every `m ≥ 62`, `√(m - 2) < β(m) < √(m - 37 / 20)`. -/
theorem lem_beta_m_bounds {m : ℕ} (hm : 62 ≤ m) :
    Real.sqrt ((m : ℝ) - 2) < SimpleGraph.zhaiShuBeta m ∧
      SimpleGraph.zhaiShuBeta m < Real.sqrt ((m : ℝ) - 37 / 20) :=
  ⟨SimpleGraph.sqrt_sub_two_lt_zhaiShuBeta (by omega),
    SimpleGraph.zhaiShuBeta_lt_sqrt_sub_one_point_eight_five hm⟩

/-- Every spectral extremal triangle-free non-bipartite graph `G` of even size `m ≥ 258` satisfies
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`. -/
theorem isSpectralExtremal_spectral_window {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius ∧
      G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20) := by
  have hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius :=
    (lem_Lm_bounds hm_even (by omega)).1.trans_le
      (hG.adjSpectralRadius_le (graphLm m)
        (graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)))
  let H := nonIsolatedInduce G
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
      ((isTriangleFreeNonBipartiteOfSize_nonIsolatedInduce_iff G m).mpr
        ((isSpectralExtremal_iff m G).mp hG).1) with ⟨hcf, hnb, hm_eq⟩
  have hle : H.adjSpectralRadius ≤ SimpleGraph.zhaiShuBeta m := by
    simpa [hm_eq] using hcf.adjSpectralRadius_le_zhaiShuBeta hnb
  have hne : H.adjSpectralRadius ≠ SimpleGraph.zhaiShuBeta m := fun heq ↦
    (Nat.not_even_iff_odd.mpr (by
      rw [← hm_eq]
      exact ((hcf.adjSpectralRadius_eq_zhaiShuBeta_iff hnb (degree_nonIsolatedInduce_pos G)).mp
        (by simpa [hm_eq] using heq)).1)) hm_even
  refine ⟨hlo, ?_⟩
  rw [← adjSpectralRadius_nonIsolatedInduce G]
  exact (lt_of_le_of_ne hle hne).trans (lem_beta_m_bounds (by omega)).2

private lemma window_facts {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    G.CliqueFree 3 ∧ G.edgeFinset.card = m ∧ Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius ∧
      G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20) :=
  let ⟨hlo, hhi⟩ := isSpectralExtremal_spectral_window hm_even hm hG
  let ⟨hcf, _, hm_eq⟩ :=
    (isTriangleFreeNonBipartiteOfSize_iff m G).mp ((isSpectralExtremal_iff m G).mp hG).1
  ⟨hcf, hm_eq, hlo, hhi⟩

/-- For even `m ≥ 258`, a spectral extremal graph `G` contains no induced odd cycle `C_s` with
`s ≥ 7`. -/
theorem lem_C5_no_odd_cycle_ge_seven {V : Type*} [Fintype V] {m s : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G)
    (hs_odd : Odd s) (hs_ge : 7 ≤ s) : IsEmpty (SimpleGraph.cycleGraph s ↪g G) :=
  let ⟨hcf, hm_eq, hlo, hhi⟩ := window_facts hm_even hm hG
  isEmpty_embedding_cycleGraph_of_odd_ge_seven hs_odd hs_ge hcf hm_eq hm hlo hhi

/-- For even `m ≥ 258`, a spectral extremal graph `G` contains none of `H_1, H_2, H_3` as an
induced subgraph. -/
theorem lem_H123 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    IsEmpty (graphH1 ↪g G) ∧ IsEmpty (graphH2 ↪g G) ∧ IsEmpty (graphH3 ↪g G) :=
  let ⟨hcf, hm_eq, hlo, hhi⟩ := window_facts hm_even hm hG
  isEmpty_embedding_graphH123 hcf hm_eq hm hlo hhi

/-- For even `m ≥ 258`, a spectral extremal graph `G` contains none of `T_1, T_2, T_3, T_4` as an
induced subgraph. -/
theorem lem_T1234 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    IsEmpty (graphT1 ↪g G) ∧ IsEmpty (graphT2 ↪g G) ∧
      IsEmpty (graphT3 ↪g G) ∧ IsEmpty (graphT4 ↪g G) :=
  let ⟨hcf, hm_eq, hlo, hhi⟩ := window_facts hm_even hm hG
  isEmpty_embedding_graphT1234 hcf hm_eq hm hlo hhi

/-- For even `m ≥ 258`, a spectral extremal graph `G` contains none of `J_1, J_2, J_3, J_4` as an
induced subgraph. -/
theorem lem_J1234 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    IsEmpty (graphJ1 ↪g G) ∧ IsEmpty (graphJ2 ↪g G) ∧
      IsEmpty (graphJ3 ↪g G) ∧ IsEmpty (graphJ4 ↪g G) :=
  let ⟨hcf, hm_eq, hlo, hhi⟩ := window_facts hm_even hm hG
  isEmpty_embedding_graphJ1234 hcf hm_eq hm hlo hhi

/-- Unconditional exclusion of `L_1, L_2, L_4` for spectral extremal graphs (`Even m`, `258 ≤ m`).
-/
theorem lem_L124 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    IsEmpty (graphL1 ↪g G) ∧ IsEmpty (graphL2 ↪g G) ∧ IsEmpty (graphL4 ↪g G) :=
  let ⟨hcf, hm_eq, hlo, hhi⟩ := window_facts hm_even hm hG
  isEmpty_embedding_graphL124 hcf hm_eq hm hlo hhi

/-- A triangle-free graph contains no three pairwise adjacent vertices. -/
theorem not_tri {V : Type*} {H : SimpleGraph V} (hcf : H.CliqueFree 3) {a b c : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) : False := by
  classical
  exact hcf ({a, b, c} : Finset V) ⟨fun p hp q hq hpq ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | exact hab | exact hab.symm | exact hbc | exact hbc.symm |
        exact hac | exact hac.symm,
    Finset.card_eq_three.mpr ⟨_, _, _, hab.ne, hac.ne, hbc.ne, rfl⟩⟩

/-! ### 2. Connectedness and Claim 4.1 (Shortest Odd Cycle $C_5$) -/

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have _hne : Nonempty C.supp := let ⟨v, hv⟩ := C.nonempty_supp; ⟨⟨v, hv⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  exact ⟨p.induce C.supp fun z hz ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
    exact (SimpleGraph.ConnectedComponent.sound
      (p.reachable_of_mem_support p.start_mem_support hz)).symm⟩

private lemma max_component_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∃ C : G.ConnectedComponent, ∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
      (G.induce C.supp).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp (fun (h0 : x = 0) ↦ by simp [h0] at hx1)
  let C := G.connectedComponentMk v₀
  have hxH_eig : (G.induce C.supp).adjMatrix ℝ *ᵥ (fun u : C.supp ↦ x u.1) =
      G.adjSpectralRadius • (fun u : C.supp ↦ x u.1) := by
    ext ⟨u, hu⟩
    have hgu := congrFun heig u
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Pi.smul_apply, smul_eq_mul] at hgu ⊢
    rw [← hgu, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ C.supp)))]
    · exact Finset.sum_bij (fun (w : C.supp) _ ↦ w.1)
        (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    · intro w _ hw
      have hnot : ¬ G.Adj u w := fun hadj ↦ hw <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
        exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩
      simp [hnot]
  exact ⟨C, inferInstance, inferInstance,
    ((connected_induce_supp C).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      (fun u ↦ hx_nn u.1) (fun h0 ↦ hv₀ (congrFun h0 ⟨v₀, rfl⟩)) hxH_eig).symm⟩

/-- For any even `m ≥ 6` and any spectral extremal graph `G` of size `m`, `nonIsolatedInduce G`
is connected. -/
theorem nonIsolatedInduce_connected_of_isSpectralExtremal {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hm_even : Even m) (_hm : 6 ≤ m)
    (hG : IsSpectralExtremal m G) : (nonIsolatedInduce G).Connected := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hH_cf, hH_nb, hH_m⟩
  have hne_V : Nonempty (nonIsolatedSet G) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : H.edgeFinset.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun e _ ↦ Sym2.ind (fun a _ ↦ hemp.false a) e)
    omega
  by_contra hnot_conn
  obtain ⟨C₁, _, _, hC₁_rho⟩ := max_component_adjSpectralRadius (G := H)
  obtain ⟨u₁, hu₁⟩ := C₁.nonempty_supp
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : nonIsolatedSet G, u₂ ∉ C₁.supp := by
    by_contra! hall
    exact hnot_conn (SimpleGraph.Connected.mk fun a b ↦
      SimpleGraph.ConnectedComponent.exact ((hall a).trans (hall b).symm))
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hu₂ (h ▸ hu₁)
  obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp
    (by rw [H.card_neighborFinset_eq_degree]; exact degree_nonIsolatedInduce_pos G u₂)
  have hadj_uw : H.Adj u₂ w₂ := (H.mem_neighborFinset u₂ w₂).mp hw₂
  have hadj_in_C : ∀ {x y : nonIsolatedSet G}, H.Adj x y → x ∈ C₁.supp → y ∈ C₁.supp :=
    fun hxy hx ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hx]
      exact (SimpleGraph.ConnectedComponent.sound hxy.reachable).symm
  have hadj_from_u₂ : ∀ {x : nonIsolatedSet G}, H.Adj u₂ x → x ∉ C₁.supp := fun hux hx ↦
    hu₂ (hadj_in_C hux.symm hx)
  have hw₂_notC : w₂ ∉ C₁.supp := hadj_from_u₂ hadj_uw
  let V' := {v : nonIsolatedSet G // v ≠ u₂}
  let H' : SimpleGraph V' :=
    { Adj := fun a b ↦ H.Adj a.1 b.1 ∨ (a.1 = u₁ ∧ H.Adj u₂ b.1) ∨ (b.1 = u₁ ∧ H.Adj a.1 u₂)
      symm := ⟨fun {a b} h ↦ by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [Or.inl h.symm, Or.inr (.inr ⟨h1, h2.symm⟩), Or.inr (.inl ⟨h1, h2.symm⟩)]⟩
      loopless := ⟨fun {a} h ↦ by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [H.loopless.irrefl a.1 h, hadj_from_u₂ h2 (h1 ▸ hu₁),
          hadj_from_u₂ h2.symm (h1 ▸ hu₁)]⟩ }
  let merge : nonIsolatedSet G → V' := fun v ↦ if hv : v = u₂ then ⟨u₁, hu₁₂⟩ else ⟨v, hv⟩
  have hmerge_pos : merge u₂ = ⟨u₁, hu₁₂⟩ := by
    dsimp only [merge]; split_ifs with h; exacts [rfl, absurd rfl h]
  have hmerge_neg : ∀ {v} (hv : v ≠ u₂), merge v = ⟨v, hv⟩ := fun hv ↦ by
    dsimp only [merge]; split_ifs with h; exacts [absurd h hv, rfl]
  have hmerge_adj : ∀ {x y : nonIsolatedSet G}, H.Adj x y → H'.Adj (merge x) (merge y) :=
    fun {x y} hxy ↦ by
      dsimp only [merge]; split_ifs with hx hy hy
      · exact absurd (hx ▸ hy ▸ hxy) (H.loopless.irrefl _)
      · exact Or.inr (.inl ⟨rfl, hx ▸ hxy⟩)
      · exact Or.inr (.inr ⟨rfl, hy ▸ hxy⟩)
      · exact Or.inl hxy
  have htri_u1 : ∀ {x y z : V'}, x.1 = u₁ → H'.Adj x y → H'.Adj y z → H'.Adj z x → False :=
    fun {x y z} hx hxy hyz hzx ↦ by
      have hy1 : y.1 ≠ u₁ := fun h ↦ hxy.ne (Subtype.ext (hx.trans h.symm))
      have hz1 : z.1 ≠ u₁ := fun h ↦ hzx.ne' (Subtype.ext (hx.trans h.symm))
      have hyz_H : H.Adj y.1 z.1 := by
        rcases hyz with h | ⟨h, _⟩ | ⟨h, _⟩; exacts [h, absurd h hy1, absurd h hz1]
      have lift : ∀ {w : V'}, H'.Adj x w → (w.1 ∈ C₁.supp → H.Adj u₁ w.1) ∧
          (w.1 ∉ C₁.supp → H.Adj u₂ w.1) := fun {w} hxw ↦ by
        have hw1 : w.1 ≠ u₁ := fun h ↦ hxw.ne (Subtype.ext (hx.trans h.symm))
        refine ⟨fun hwC ↦ ?_, fun hwC ↦ ?_⟩ <;> rcases hxw with h | ⟨_, h⟩ | ⟨h1, _⟩
        · exact hx ▸ h
        · exact absurd hwC (hadj_from_u₂ h)
        · exact absurd h1 hw1
        · exact absurd (hadj_in_C h (hx ▸ hu₁)) hwC
        · exact h
        · exact absurd h1 hw1
      by_cases hyC : y.1 ∈ C₁.supp
      · exact not_tri hH_cf ((lift hxy).1 hyC) hyz_H ((lift hzx.symm).1 (hadj_in_C hyz_H hyC))
      · exact not_tri hH_cf ((lift hxy).2 hyC) hyz_H
          ((lift hzx.symm).2 fun hz ↦ hyC (hadj_in_C hyz_H.symm hz))
  have hH'_cf : H'.CliqueFree 3 := fun s hs ↦ by
    rw [SimpleGraph.isNClique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 := hs.1 (by simp) (by simp) hab
    have h2 := hs.1 (by simp) (by simp) hbc
    have h3 := hs.1 (by simp) (by simp) hac.symm
    by_cases ha : a.1 = u₁; · exact htri_u1 ha h1 h2 h3
    by_cases hb : b.1 = u₁; · exact htri_u1 hb h2 h3 h1
    by_cases hc : c.1 = u₁; · exact htri_u1 hc h3 h1 h2
    have fold : ∀ {p q : V'}, p.1 ≠ u₁ → q.1 ≠ u₁ → H'.Adj p q → H.Adj p.1 q.1 := by
      rintro p q hp hq (h | ⟨h', _⟩ | ⟨h', _⟩); exacts [h, absurd h' hp, absurd h' hq]
    exact not_tri hH_cf (fold ha hb h1) (fold hb hc h2) (fold ha hc h3.symm)
  have hH'_nb : ¬ H'.IsBipartite := fun ⟨col⟩ ↦
    hH_nb ⟨SimpleGraph.Coloring.mk (fun x ↦ col (merge x)) fun hxy ↦ col.valid (hmerge_adj hxy)⟩
  have hpair : ∀ {a₁ b₁ a₂ b₂ : nonIsolatedSet G}, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      merge a₁ = merge a₂ → merge b₁ = merge b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    have hm_eq : ∀ {p q}, merge p = merge q →
        p = q ∨ (p = u₁ ∧ q = u₂) ∨ (p = u₂ ∧ q = u₁) := fun {p q} hpq ↦ by
      dsimp only [merge] at hpq; split_ifs at hpq with hp hq hq
      · exact .inl (hp.trans hq.symm)
      · exact .inr (.inr ⟨hp, (Subtype.ext_iff.mp hpq).symm⟩)
      · exact .inr (.inl ⟨Subtype.ext_iff.mp hpq, hq⟩)
      · exact .inl (Subtype.ext_iff.mp hpq)
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hma hmb
    rcases hm_eq hma with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hm_eq hmb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd rfl ha₁.ne |
        exact absurd hu₁ (hadj_from_u₂ ha₁) | exact absurd hu₁ (hadj_from_u₂ ha₂) |
        exact absurd (hadj_in_C ha₁ hu₁) (hadj_from_u₂ ha₂) |
        exact absurd (hadj_in_C ha₂ hu₁) (hadj_from_u₂ ha₁) |
        exact absurd (hadj_in_C ha₂ (hadj_in_C ha₁.symm hu₁)) hu₂ |
        exact absurd (hadj_in_C ha₁ (hadj_in_C ha₂.symm hu₁)) hu₂
  have hH'_m : H'.edgeFinset.card = m := by
    rw [← hH_m]; symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map merge e)
      (fun e he ↦ Sym2.ind (fun _ _ h ↦ H'.mem_edgeFinset.mpr
        (hmerge_adj (H.mem_edgeFinset.mp h))) e he)
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
          rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
          have hmk : s(merge x₁, merge y₁) = s(merge x₂, merge y₂) := by
            simpa [Sym2.map_mk] using heq
          rcases Sym2.eq_iff.mp hmk with ⟨hma, hmb⟩ | ⟨hma, hmb⟩
          · obtain ⟨rfl, rfl⟩ := hpair he₁ he₂ hma hmb; rfl
          · obtain ⟨rfl, rfl⟩ := hpair he₁ he₂.symm hma hmb; exact Sym2.eq_swap)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          rcases he with hab | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact ⟨s(a.1, b.1), H.mem_edgeFinset.mpr hab, by
              simp [Sym2.map_mk, hmerge_neg a.2, hmerge_neg b.2]⟩
          · exact ⟨s(u₂, b.1), H.mem_edgeFinset.mpr hb, by
              have ha' : (⟨u₁, hu₁₂⟩ : V') = a := Subtype.ext ha.symm
              rw [Sym2.map_mk, hmerge_pos, hmerge_neg b.2, ha']⟩
          · exact ⟨s(a.1, u₂), H.mem_edgeFinset.mpr ha, by
              have hb' : (⟨u₁, hu₁₂⟩ : V') = b := Subtype.ext hb.symm
              rw [Sym2.map_mk, hmerge_neg a.2, hmerge_pos, hb']⟩)
  let S' : Set V' := {v : V' | v.1 ∈ C₁.supp ∨ v.1 = w₂}
  have _hneS' : Nonempty S' := ⟨⟨⟨u₁, hu₁₂⟩, .inl hu₁⟩⟩
  have hS'_conn : (H'.induce S').Connected := SimpleGraph.Connected.mk fun x y ↦ by
    have hreach : ∀ z : S', (H'.induce S').Reachable ⟨⟨u₁, hu₁₂⟩, .inl hu₁⟩ z := by
      rintro ⟨⟨z, _⟩, hzC | rfl⟩
      · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu₁.trans hzC.symm)
        let fC : H.induce C₁.supp →g H'.induce S' :=
          ⟨fun v ↦ ⟨⟨v.1, fun h ↦ hu₂ (h ▸ v.2)⟩, .inl v.2⟩, fun h ↦ .inl h⟩
        exact ⟨(p.induce C₁.supp fun _ hv ↦ by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu₁]
          exact (SimpleGraph.ConnectedComponent.sound
            (p.reachable_of_mem_support p.start_mem_support hv)).symm).map fC⟩
      · exact SimpleGraph.Adj.reachable (.inr (.inl ⟨rfl, hadj_uw⟩))
    exact (hreach x).symm.trans (hreach y)
  let C₁' : Set S' := {v : S' | v.1.1 ∈ C₁.supp}
  have hiso_C : H.induce C₁.supp ≃g (H'.induce S').induce C₁' :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨⟨v, fun h ↦ hu₂ (h ▸ hv)⟩, .inl hv⟩, hv⟩
      invFun := fun ⟨⟨⟨v, _⟩, _⟩, hv⟩ ↦ ⟨v, hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
        exacts [h, absurd b.2 (hadj_from_u₂ h), absurd a.2 (hadj_from_u₂ h.symm)], .inl⟩ }
  have hlt_rho : H.adjSpectralRadius < H'.adjSpectralRadius :=
    calc H.adjSpectralRadius
        = (H.induce C₁.supp).adjSpectralRadius := hC₁_rho.symm
      _ = ((H'.induce S').induce C₁').adjSpectralRadius := hiso_C.adjSpectralRadius_eq
      _ < (H'.induce S').adjSpectralRadius :=
          hS'_conn.adjSpectralRadius_induce_lt_of_ssubset ⟨⟨⟨u₁, hu₁₂⟩, .inl hu₁⟩, hu₁⟩
            (fun huniv ↦ hw₂_notC <| show (⟨⟨w₂, hadj_uw.ne'⟩, .inr rfl⟩ : S') ∈ C₁' from
              huniv ▸ trivial)
      _ ≤ H'.adjSpectralRadius := SimpleGraph.adjSpectralRadius_induce_le H' S'
  exact hlt_rho.not_ge (hH_ext.adjSpectralRadius_le H'
    ((isTriangleFreeNonBipartiteOfSize_iff m H').mpr ⟨hH'_cf, hH'_nb, hH'_m⟩))

private lemma embedding_cycleGraph_of_min_odd_isCycle {V : Type*} {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hodd : Odd c.length) (hmin : c.length = G.oddGirth)
    (hle5 : 5 ≤ c.length) :
    Nonempty (SimpleGraph.cycleGraph c.length ↪g G) := by
  classical
  have h_sub : ∀ {i j : ℕ}, i < j → j < c.length → G.Adj (c.getVert i) (c.getVert j) →
      j - i = 1 ∨ (i = 0 ∧ j = c.length - 1) := by
    intro i j hij hj hadj
    by_contra! hcon
    let w₁ : G.Walk (c.getVert i) (c.getVert i) :=
      (((c.drop i).take (j - i)).copy rfl (by simp [Nat.add_sub_of_le hij.le])).concat hadj.symm
    let w₂ : G.Walk (c.getVert i) (c.getVert i) :=
      (((c.drop j).copy rfl rfl).append (c.take i)).cons hadj
    have hw₁_len : w₁.length = j - i + 1 := by simp [w₁]; omega
    have hw₂_len : w₂.length = c.length - j + i + 1 := by simp [w₂]; omega
    have hw₁_lt : w₁.length < c.length := by
      have : j - i ≠ c.length - 1 := fun heq ↦ hcon.2 (by omega) (by omega)
      omega
    have hw₂_lt : w₂.length < c.length := by have := hcon.1; omega
    have hodd_or : Odd w₁.length ∨ Odd w₂.length := by
      by_contra! hev
      have hev_sum : Even (w₁.length + w₂.length) := hev.1.add hev.2
      rw [show w₁.length + w₂.length = c.length + 2 by omega] at hev_sum
      exact (Nat.not_even_iff_odd.mpr (by simpa [Nat.odd_add] using hodd)) hev_sum
    rcases hodd_or with h1 | h2
    · have := w₁.oddGirth_le_length_of_odd h1; omega
    · have := w₂.oddGirth_le_length_of_odd h2; omega
  have hinj : Function.Injective (fun x : Fin c.length ↦ c.getVert x.1) := fun x y hxy ↦
    Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt x.2) (Nat.le_sub_one_of_lt y.2) hxy)
  have hf : ∀ {x y : Fin c.length}, x.1 < y.1 → G.Adj (c.getVert x.1) (c.getVert y.1) →
      (x - y).val = 1 ∨ (y - x).val = 1 := fun {x y} hlt hadj ↦ by
    rcases h_sub hlt y.2 hadj with h1 | ⟨hx0, hy⟩
    · right; rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hlt.le)]; omega
    · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
  have hb : ∀ {u v : Fin c.length}, (v - u).val = 1 →
      G.Adj (c.getVert u.1) (c.getVert v.1) := fun {u v} hvu ↦ by
    have hveq : v.1 = (u.1 + 1) % c.length := by
      rcases le_or_gt u.1 v.1 with huv | hvu_lt
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr huv)] at hvu
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hvu_lt)] at hvu
        have hu : u.1 = c.length - 1 := by omega
        rw [hu, show c.length - 1 + 1 = c.length by omega, Nat.mod_self]; omega
    rcases Nat.lt_or_ge (u.1 + 1) c.length with huv | huv
    · rw [hveq, Nat.mod_eq_of_lt huv]; exact c.adj_getVert_succ u.2
    · have hadj := c.adj_getVert_succ u.2
      rw [show u.1 + 1 = c.length by omega, c.getVert_length] at hadj
      rwa [hveq, show u.1 + 1 = c.length by omega, Nat.mod_self, c.getVert_zero]
  refine ⟨⟨⟨fun x ↦ c.getVert x.1, hinj⟩, fun {x y} ↦ ?_⟩⟩
  rw [SimpleGraph.cycleGraph_adj']
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun h1 ↦ (hb h1).symm) hb⟩
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact hf hlt hadj
  · exact absurd (congrArg c.getVert heq) (G.ne_of_adj hadj)
  · rw [or_comm]; exact hf hgt hadj.symm

/-- For any even `m ≥ 258` and any spectral extremal graph `G` of size `m`,
`nonIsolatedInduce G` has odd girth `5` and contains an induced `5`-cycle. -/
theorem claim_4_1_oddGirth_eq_five {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    (nonIsolatedInduce G).oddGirth = 5 ∧
      Nonempty (SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G) := by
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hH_cf, hH_nb, _⟩
  obtain ⟨a, c, hc, hodd, hmin⟩ := SimpleGraph.exists_oddGirth_eq_length hH_nb
  have h5 : 5 ≤ c.length := by
    rw [← hmin, ← ENat.natCast_le_natCast, SimpleGraph.natCast_oddGirth_eq_eoddGirth hH_nb]
    exact SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mp hH_cf
  have hemb := embedding_cycleGraph_of_min_odd_isCycle hc hodd hmin.symm h5
  have hlt7 : c.length < 7 := by
    by_contra! hge7
    exact (lem_C5_no_odd_cycle_ge_seven hm_even hm hH_ext hodd hge7).false hemb.some
  have hs5 : c.length = 5 := by rcases hodd with ⟨k, hk⟩; omega
  exact ⟨by rw [hmin, hs5], hs5 ▸ hemb⟩

/-! ### 3. Claim 4.2: Distance $\le 2$ and At Most One Vertex at Distance $2$ from $C_5$ -/

/-- Cyclically shifting an induced `C_5` embedding by `k : Fin 5`. -/
theorem c5_shift_emb {V : Type*} {H : SimpleGraph V} (f : SimpleGraph.cycleGraph 5 ↪g H)
    (k : Fin 5) : ∃ f' : SimpleGraph.cycleGraph 5 ↪g H, ∀ i : Fin 5, f' i = f (i + k) :=
  ⟨⟨⟨fun i ↦ f (i + k), fun _ _ h ↦ add_right_cancel (f.injective h)⟩, fun {a b} ↦ by
    change H.Adj (f (a + k)) (f (b + k)) ↔ _
    rw [f.map_rel_iff]; simp [SimpleGraph.cycleGraph_adj]⟩, fun _ ↦ rfl⟩

/-- Reflecting an induced `C_5` embedding about `k : Fin 5`. -/
theorem c5_rev_emb {V : Type*} {H : SimpleGraph V} (f : SimpleGraph.cycleGraph 5 ↪g H)
    (k : Fin 5) : ∃ f' : SimpleGraph.cycleGraph 5 ↪g H, ∀ i : Fin 5, f' i = f (k - i) :=
  ⟨⟨⟨fun i ↦ f (k - i), fun _ _ h ↦ sub_right_injective (f.injective h)⟩, fun {a b} ↦ by
    change H.Adj (f (k - a)) (f (k - b)) ↔ _
    rw [f.map_rel_iff]; simp only [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]⟩,
    fun _ ↦ rfl⟩

/-- Replacing vertex `1` of an induced `C_5` by a `{0, 2}`-neighbor yields an induced `C_5`. -/
theorem c5_rot_emb {V : Type*} {H : SimpleGraph V} (f : SimpleGraph.cycleGraph 5 ↪g H)
    {x : V} (hx : ∀ i : Fin 5, x ≠ f i) (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2) :
    ∃ f' : SimpleGraph.cycleGraph 5 ↪g H, ∀ i : Fin 5, f' i = ![x, f 0, f 4, f 3, f 2] i := by
  let g : Fin 5 → V := ![x, f 0, f 4, f 3, f 2]
  have hinj : Function.Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (hx _) | exact absurd hab.symm (hx _) |
        exact absurd (f.injective hab) (by decide)
  have h0 : H.Adj x (f 0) := (hxS 0).mpr (Or.inl rfl)
  have h2 : H.Adj x (f 2) := (hxS 2).mpr (Or.inr rfl)
  have hn : ∀ i : Fin 5, i ≠ 0 → i ≠ 2 → ¬ H.Adj x (f i) := fun i h0' h2' h ↦
    ((hxS i).mp h).elim h0' h2'
  refine ⟨⟨⟨g, hinj⟩, fun {a b} ↦ ?_⟩, fun _ ↦ rfl⟩
  fin_cases a <;> fin_cases b <;> first
    | exact ⟨fun h ↦ absurd h (H.loopless.irrefl _),
        fun h ↦ absurd h (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj _ _)⟩
    | exact iff_of_true (by first | exact h0 | exact h0.symm | exact h2 | exact h2.symm |
        exact f.map_rel_iff.mpr (by decide)) (by decide)
    | exact iff_of_false (by first | exact hn _ (by decide) (by decide) |
        exact fun h ↦ hn _ (by decide) (by decide) h.symm |
        exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)

/-- Generic exclusion of a `(5 + k)`-vertex induced subgraph extending an induced `C_5`. -/
theorem not_c5_ext {k : ℕ} {V : Type*} {H : SimpleGraph V} {K : SimpleGraph (Fin (5 + k))}
    (hK : IsEmpty (K ↪g H)) (f : SimpleGraph.cycleGraph 5 ↪g H) (xs : Fin k → V)
    (hfx : ∀ r : Fin k, ∀ i : Fin 5, f i ≠ xs r) (hxs_inj : Function.Injective xs)
    (hcyc : ∀ a b : Fin 5, a < b →
      (K.Adj (Fin.castAdd k a) (Fin.castAdd k b) ↔ (SimpleGraph.cycleGraph 5).Adj a b))
    (hfx_adj : ∀ (r : Fin k) (i : Fin 5),
      K.Adj (Fin.castAdd k i) (Fin.natAdd 5 r) ↔ H.Adj (f i) (xs r))
    (hxx_adj : ∀ r s : Fin k, r < s →
      (K.Adj (Fin.natAdd 5 r) (Fin.natAdd 5 s) ↔ H.Adj (xs r) (xs s))) : False := by
  let g : Fin (5 + k) → V := fun p ↦ if hp : p.1 < 5 then f ⟨p.1, hp⟩ else xs ⟨p.1 - 5, by omega⟩
  have hg_lt : ∀ a : Fin 5, g (Fin.castAdd k a) = f a := fun a ↦ by simp [g, a.2]
  have hg_ge : ∀ r : Fin k, g (Fin.natAdd 5 r) = xs r := fun r ↦ by simp [g]
  have hinj : Function.Injective g := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · simp only [g, hi5, hj5, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (f.injective hij))
    · simp only [g, hi5, hj5, ↓reduceDIte] at hij
      exact absurd hij (hfx ⟨j - 5, by omega⟩ ⟨i, hi5⟩)
    · simp only [g, hi5, hj5, ↓reduceDIte] at hij
      exact absurd hij.symm (hfx ⟨i - 5, by omega⟩ ⟨j, hj5⟩)
    · simp only [g, hi5, hj5, ↓reduceDIte] at hij
      have hsub : i - 5 = j - 5 := by simpa using congrArg Fin.val (hxs_inj hij)
      exact Fin.ext (show i = j by omega)
  have hadj : ∀ i j : Fin (5 + k), i < j → (K.Adj i j ↔ H.Adj (g i) (g j)) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i < j at hij
    by_cases hi5 : i < 5 <;> by_cases hj5 : j < 5
    · let a : Fin 5 := ⟨i, hi5⟩; let b : Fin 5 := ⟨j, hj5⟩
      have h1 : (⟨i, hi⟩ : Fin (5 + k)) = Fin.castAdd k a := rfl
      have h2 : (⟨j, hj⟩ : Fin (5 + k)) = Fin.castAdd k b := rfl
      rw [h1, h2, hg_lt, hg_lt]; exact (hcyc a b hij).trans f.map_rel_iff.symm
    · let a : Fin 5 := ⟨i, hi5⟩; let r : Fin k := ⟨j - 5, by omega⟩
      have h1 : (⟨i, hi⟩ : Fin (5 + k)) = Fin.castAdd k a := rfl
      have h2 : (⟨j, hj⟩ : Fin (5 + k)) = Fin.natAdd 5 r := Fin.ext (by simp [r]; omega)
      rw [h1, h2, hg_lt, hg_ge]; exact hfx_adj r a
    · omega
    · let r : Fin k := ⟨i - 5, by omega⟩; let s : Fin k := ⟨j - 5, by omega⟩
      have h1 : (⟨i, hi⟩ : Fin (5 + k)) = Fin.natAdd 5 r := Fin.ext (by simp [r]; omega)
      have h2 : (⟨j, hj⟩ : Fin (5 + k)) = Fin.natAdd 5 s := Fin.ext (by simp [s]; omega)
      rw [h1, h2, hg_ge, hg_ge]; exact hxx_adj r s (by change i - 5 < j - 5; omega)
  refine hK.false ⟨⟨g, hinj⟩, fun {i j} ↦ ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hadj i j h).symm
  · exact ⟨fun h' ↦ absurd rfl (H.ne_of_adj h'), fun h' ↦ absurd rfl (K.ne_of_adj h')⟩
  · rw [H.adj_comm, K.adj_comm]; exact (hadj j i h).symm

/-- Injectivity of a 2-element vector `![x, y]` for distinct `x ≠ y`. -/
theorem inj2 {V : Type*} {x y : V} (hxy : x ≠ y) :
    Function.Injective (![x, y] : Fin 2 → V) := fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hxy | exact absurd h.symm hxy

private lemma inj3 {V : Type*} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x, y, z] : Fin 3 → V) := fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> dsimp at h <;> first
    | rfl | exact absurd h hxy | exact absurd h.symm hxy | exact absurd h hxz
    | exact absurd h.symm hxz | exact absurd h hyz | exact absurd h.symm hyz

private lemma not_J1_of_pendant2 {V : Type*} {H : SimpleGraph V} (hJ1 : IsEmpty (graphJ1 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0) (hxy_adj : H.Adj x y)
    (hy_none : ∀ i : Fin 5, ¬ H.Adj y (f i)) : False :=
  not_c5_ext (k := 2) hJ1 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy]) (inj2 hxy)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · exact iff_of_false (by fin_cases i <;> decide) fun h ↦ hy_none i h.symm)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide) | exact iff_of_true (by decide) hxy_adj)

/-- Exclusion of two degree-2 `C_5`-neighbors at `{0, 2}` and `{2, 4}` via `H_3`. -/
theorem not_H3_of_two {V : Type*} {H : SimpleGraph V} (hH3 : IsEmpty (graphH3 ↪g H))
    (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 2 ∨ i = 4) : False :=
  not_c5_ext (k := 2) hH3 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy]) (inj2 hxy)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_false (by decide) fun hadj ↦
          not_tri hcf ((hxS 2).mpr (.inr rfl)) ((hyS 2).mpr (.inl rfl)).symm hadj)

/-- Forced adjacency between degree-2 `C_5`-neighbors at `{0, 2}` and `{1, 3}` via `H_2`. -/
theorem adj_of_not_H2 {V : Type*} {H : SimpleGraph V} (hH2 : IsEmpty (graphH2 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 1 ∨ i = 3) : H.Adj x y := by
  by_contra hnadj
  exact not_c5_ext (k := 2) hH2 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy]) (inj2 hxy)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide) | exact iff_of_false (by decide) hnadj)

/-- Exclusion of `{0, 2}` and `{1, 3}` neighbors plus an isolated pendant at `1` via `L_4`. -/
theorem not_L4_of_nonadj {V : Type*} {H : SimpleGraph V} (hL4 : IsEmpty (graphL4 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y z : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hz : ∀ i : Fin 5, f i ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 1 ∨ i = 3)
    (hxy_adj : H.Adj x y) (hzS : ∀ i : Fin 5, H.Adj z (f i) ↔ i = 1)
    (hnxz : ¬ H.Adj x z) (hnyz : ¬ H.Adj y z) : False :=
  not_c5_ext (k := 3) hL4 f ![x, y, z]
    (fun r ↦ by fin_cases r; exacts [hx, hy, hz]) (inj3 hxy hxz hyz)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide
      · rw [H.adj_comm, hzS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_true (by decide) hxy_adj
      | exact iff_of_false (by decide) hnxz
      | exact iff_of_false (by decide) hnyz)

private lemma not_J2_of_two_pendants {V : Type*} {H : SimpleGraph V}
    (hJ2 : IsEmpty (graphJ2 ↪g H)) (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H)
    {v w₁ w₂ : V} (hv : ∀ i : Fin 5, f i ≠ v) (hw₁ : ∀ i : Fin 5, f i ≠ w₁)
    (hw₂ : ∀ i : Fin 5, f i ≠ w₂) (hvw₁ : v ≠ w₁) (hvw₂ : v ≠ w₂) (hw₁₂ : w₁ ≠ w₂)
    (hvS : ∀ i : Fin 5, H.Adj v (f i) ↔ i = 0 ∨ i = 2)
    (h1 : H.Adj v w₁) (h2 : H.Adj v w₂)
    (hw₁S : ∀ i : Fin 5, ¬ H.Adj w₁ (f i)) (hw₂S : ∀ i : Fin 5, ¬ H.Adj w₂ (f i)) : False :=
  not_c5_ext (k := 3) hJ2 f ![v, w₁, w₂]
    (fun r ↦ by fin_cases r; exacts [hv, hw₁, hw₂]) (inj3 hvw₁ hvw₂ hw₁₂)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hvS]; fin_cases i <;> decide
      · exact iff_of_false (by fin_cases i <;> decide) fun h ↦ hw₁S i h.symm
      · exact iff_of_false (by fin_cases i <;> decide) fun h ↦ hw₂S i h.symm)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_true (by decide) h1
      | exact iff_of_true (by decide) h2
      | exact iff_of_false (by decide) fun hadj ↦ not_tri hcf h1 hadj h2)

private lemma not_L1_of_common_dist2 {V : Type*} {H : SimpleGraph V}
    (hL1 : IsEmpty (graphL1 ↪g H)) (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H)
    {v z w : V} (hv : ∀ i : Fin 5, f i ≠ v) (hz : ∀ i : Fin 5, f i ≠ z)
    (hw : ∀ i : Fin 5, f i ≠ w) (hvz : v ≠ z) (hvw : v ≠ w) (hzw : z ≠ w)
    (hvS : ∀ i : Fin 5, H.Adj v (f i) ↔ i = 0 ∨ i = 2)
    (hzS : ∀ i : Fin 5, H.Adj z (f i) ↔ i = 0 ∨ i = 2)
    (hvw_adj : H.Adj v w) (hzw_adj : H.Adj z w) (hwS : ∀ i : Fin 5, ¬ H.Adj w (f i)) : False := by
  have hnvz : ¬ H.Adj v z := fun h ↦
    not_tri hcf ((hvS 0).mpr (.inl rfl)) ((hzS 0).mpr (.inl rfl)).symm h
  have hnz3 : ¬ H.Adj z (f 3) := fun h ↦ by
    rcases (hzS 3).mp h with e | e <;> exact absurd e (by decide)
  have hnz4 : ¬ H.Adj z (f 4) := fun h ↦ by
    rcases (hzS 4).mp h with e | e <;> exact absurd e (by decide)
  have hnv1 : ¬ H.Adj v (f 1) := fun h ↦ by
    rcases (hvS 1).mp h with e | e <;> exact absurd e (by decide)
  have hf1_n_z : ¬ H.Adj (f 1) z := fun h ↦
    not_tri hcf (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1))
      h ((hzS 0).mpr (.inl rfl)).symm
  obtain ⟨g, hg⟩ := c5_rot_emb f (fun i h ↦ hv i h.symm) hvS
  obtain ⟨f', hf'⟩ := c5_rev_emb g 1
  have hfv : ∀ i : Fin 5, f' i = ![f 0, v, f 2, f 3, f 4] i := fun i ↦ by
    fin_cases i <;> simp [hf', hg]
  refine not_c5_ext (k := 3) hL1 f' ![z, f 1, w]
    (fun r i h ↦ by
      rw [hfv] at h; fin_cases r <;> fin_cases i <;> dsimp at h <;> first
        | exact hvz h | exact hz _ h | exact hv 1 h.symm | exact hvw h | exact hw _ h
        | exact absurd (f.injective h) (by decide))
    (inj3 (hz 1).symm hzw (hw 1))
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp <;> rw [hfv] <;> fin_cases i <;> dsimp
      · exact iff_of_true (by decide) ((hzS 0).mpr (.inl rfl)).symm
      · exact iff_of_false (by decide) hnvz
      · exact iff_of_true (by decide) ((hzS 2).mpr (.inr rfl)).symm
      · exact iff_of_false (by decide) fun h ↦ hnz3 h.symm
      · exact iff_of_false (by decide) fun h ↦ hnz4 h.symm
      · exact iff_of_true (by decide)
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1))
      · exact iff_of_false (by decide) fun h ↦ hnv1 h
      · exact iff_of_true (by decide)
          (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 5).Adj 2 1))
      · exact iff_of_false (by decide) fun h ↦
          absurd (f.map_rel_iff.mp h) (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 3 1)
      · exact iff_of_false (by decide) fun h ↦
          absurd (f.map_rel_iff.mp h) (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 4 1)
      · exact iff_of_false (by decide) fun h ↦ hwS 0 h.symm
      · exact iff_of_true (by decide) hvw_adj
      · exact iff_of_false (by decide) fun h ↦ hwS 2 h.symm
      · exact iff_of_false (by decide) fun h ↦ hwS 3 h.symm
      · exact iff_of_false (by decide) fun h ↦ hwS 4 h.symm)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_false (by decide) fun h' ↦ hf1_n_z h'.symm
      | exact iff_of_true (by decide) hzw_adj
      | exact iff_of_false (by decide) fun h' ↦ hwS 1 h'.symm)

private lemma not_J3_of_two_dist2 {V : Type*} {H : SimpleGraph V} (hJ3 : IsEmpty (graphJ3 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {v₁ v₂ w₁ w₂ : V}
    (hv₁ : ∀ i : Fin 5, f i ≠ v₁) (hv₂ : ∀ i : Fin 5, f i ≠ v₂)
    (hw₁ : ∀ i : Fin 5, f i ≠ w₁) (hw₂ : ∀ i : Fin 5, f i ≠ w₂)
    (hv₁₂ : v₁ ≠ v₂) (hw₁v₁ : w₁ ≠ v₁) (hw₁v₂ : w₁ ≠ v₂) (hw₂v₁ : w₂ ≠ v₁)
    (hw₂v₂ : w₂ ≠ v₂) (hw₁₂ : w₁ ≠ w₂)
    (hv₁S : ∀ i : Fin 5, H.Adj v₁ (f i) ↔ i = 0 ∨ i = 2)
    (hv₂S : ∀ i : Fin 5, H.Adj v₂ (f i) ↔ i = 0 ∨ i = 2) (hnv₁₂ : ¬ H.Adj v₁ v₂)
    (h1 : H.Adj w₁ v₁) (h2 : H.Adj w₂ v₂) (hn1v₂ : ¬ H.Adj w₁ v₂) (hn2v₁ : ¬ H.Adj w₂ v₁)
    (hw₁S : ∀ i : Fin 5, ¬ H.Adj w₁ (f i)) (hw₂S : ∀ i : Fin 5, ¬ H.Adj w₂ (f i))
    (h12 : H.Adj w₁ w₂) : False :=
  not_c5_ext (k := 4) hJ3 f ![v₁, v₂, w₁, w₂]
    (fun r ↦ by fin_cases r; exacts [hv₁, hv₂, hw₁, hw₂])
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp at hab <;> first
        | rfl | exact absurd hab hv₁₂ | exact absurd hab.symm hv₁₂
        | exact absurd hab hw₁v₁.symm | exact absurd hab.symm hw₁v₁.symm
        | exact absurd hab hw₁v₂.symm | exact absurd hab.symm hw₁v₂.symm
        | exact absurd hab hw₂v₁.symm | exact absurd hab.symm hw₂v₁.symm
        | exact absurd hab hw₂v₂.symm | exact absurd hab.symm hw₂v₂.symm
        | exact absurd hab hw₁₂ | exact absurd hab.symm hw₁₂)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hv₁S]; fin_cases i <;> decide
      · rw [H.adj_comm, hv₂S]; fin_cases i <;> decide
      · exact iff_of_false (by fin_cases i <;> decide) fun h ↦ hw₁S i h.symm
      · exact iff_of_false (by fin_cases i <;> decide) fun h ↦ hw₂S i h.symm)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_false (by decide) hnv₁₂
      | exact iff_of_true (by decide) h1.symm
      | exact iff_of_false (by decide) fun h' ↦ hn2v₁ h'.symm
      | exact iff_of_false (by decide) fun h' ↦ hn1v₂ h'.symm
      | exact iff_of_true (by decide) h2.symm
      | exact iff_of_true (by decide) h12)

private lemma bool5_c5_nbr (b0 b1 b2 b3 b4 : Bool)
    (h01 : ¬ (b0 && b1) = true) (h12 : ¬ (b1 && b2) = true) (h23 : ¬ (b2 && b3) = true)
    (h34 : ¬ (b3 && b4) = true) (h40 : ¬ (b4 && b0) = true) :
    let f : Fin 5 → Bool := ![b0, b1, b2, b3, b4]
    (∀ i : Fin 5, f i = false) ∨
      (∃ k : Fin 5, ∀ i : Fin 5, f (i + k) = true ↔ i = 0) ∨
      (∃ k : Fin 5, ∀ i : Fin 5, f (i + k) = true ↔ i = 0 ∨ i = 2) := by
  revert b0 b1 b2 b3 b4; decide

/-- Classification of any vertex's neighborhood on an induced `C_5` in a triangle-free graph. -/
theorem c5_nbr_class {V : Type*} {H : SimpleGraph V} (hcf : H.CliqueFree 3)
    (f : SimpleGraph.cycleGraph 5 ↪g H) {v : V} :
    (∀ i : Fin 5, ¬ H.Adj v (f i)) ∨
      (∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0) ∨
      (∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0 ∨ i = 2) := by
  classical
  have hno2 : ∀ i : Fin 5, ¬ (decide (H.Adj v (f i)) && decide (H.Adj v (f (i + 1)))) = true :=
    fun i h ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact not_tri hcf h.1 (f.map_rel_iff.mpr
        (by rw [SimpleGraph.cycleGraph_adj']; right; simp)) h.2
  have hb := bool5_c5_nbr _ _ _ _ _ (hno2 0) (hno2 1) (hno2 2) (hno2 3) (hno2 4)
  have hval : ∀ i : Fin 5,
      (![decide (H.Adj v (f 0)), decide (H.Adj v (f 1)), decide (H.Adj v (f 2)),
        decide (H.Adj v (f 3)), decide (H.Adj v (f 4))] i = true) ↔ H.Adj v (f i) :=
    fun i ↦ by fin_cases i <;> simp
  rcases hb with h | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl fun i ↦ by simpa [← hval i] using h i
  · exact .inr (.inl ⟨k, fun i ↦ (hval (i + k)).symm.trans (hk i)⟩)
  · exact .inr (.inr ⟨k, fun i ↦ (hval (i + k)).symm.trans (hk i)⟩)

/-- Any `C_5`-neighbor of a distance-2 vertex must have two non-adjacent neighbors on `C_5`. -/
theorem c5_dist_two_neighbor_deg2 {V : Type*} {H : SimpleGraph V} (hcf : H.CliqueFree 3)
    (hJ1 : IsEmpty (graphJ1 ↪g H)) (f : SimpleGraph.cycleGraph 5 ↪g H) {w v : V}
    (hw : ∀ i : Fin 5, f i ≠ w) (hv : ∀ i : Fin 5, f i ≠ v)
    (hwS : ∀ i : Fin 5, ¬ H.Adj w (f i)) (hwv : H.Adj w v)
    (hv_ex : ∃ i : Fin 5, H.Adj v (f i)) :
    ∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0 ∨ i = 2 := by
  rcases c5_nbr_class hcf f with h0 | ⟨k, hk⟩ | hk
  · obtain ⟨i, hi⟩ := hv_ex; exact absurd hi (h0 i)
  · obtain ⟨f', hf'⟩ := c5_shift_emb f k
    exact absurd (not_J1_of_pendant2 hJ1 f' (fun i ↦ by rw [hf']; exact hv _)
      (fun i ↦ by rw [hf']; exact hw _) hwv.ne' (fun i ↦ by rw [hf']; exact hk i) hwv.symm
      (fun i ↦ by rw [hf']; exact hwS _)) False.elim
  · exact hk

/-- A distance-2 vertex from `C_5` adjacent to a `{0, 2}`-neighbor has no other `C_5`-neighbor. -/
theorem c5_dist_two_unique_neighbor {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) (hH2 : IsEmpty (graphH2 ↪g H)) (hH3 : IsEmpty (graphH3 ↪g H))
    (hJ1 : IsEmpty (graphJ1 ↪g H)) (hL1 : IsEmpty (graphL1 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {w v z : V}
    (hw : ∀ i : Fin 5, f i ≠ w) (hv : ∀ i : Fin 5, f i ≠ v)
    (hwS : ∀ i : Fin 5, ¬ H.Adj w (f i)) (hvS : ∀ i : Fin 5, H.Adj v (f i) ↔ i = 0 ∨ i = 2)
    (hwv : H.Adj w v) (hwz : H.Adj w z) (hzv : z ≠ v) (hzdS : ∃ i : Fin 5, H.Adj z (f i)) :
    False := by
  have hzS_f : ∀ i : Fin 5, f i ≠ z := fun i h ↦ hwS i (h ▸ hwz)
  have hnz_v : ¬ H.Adj v z := fun hadj ↦ not_tri hcf hwv.symm hwz hadj
  rcases c5_nbr_class hcf f (v := z) with hz0 | ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨i, hi⟩ := hzdS; exact absurd hi (hz0 i)
  · obtain ⟨f', hf'⟩ := c5_shift_emb f k
    exact not_J1_of_pendant2 hJ1 f' (fun i ↦ by rw [hf']; exact hzS_f _)
      (fun i ↦ by rw [hf']; exact hw _) hwz.ne' (fun i ↦ by rw [hf']; exact hk i) hwz.symm
      (fun i ↦ by rw [hf']; exact hwS _)
  · have hk' : ∀ j : Fin 5, H.Adj z (f j) ↔ j - k = 0 ∨ j - k = 2 := fun j ↦ by
      simpa using hk (j - k)
    fin_cases k
    · exact not_L1_of_common_dist2 hL1 hcf f hv hzS_f hw hzv.symm hwv.ne' hwz.ne' hvS
        (fun i ↦ by simpa using hk i) hwv.symm hwz.symm hwS
    · exact hnz_v (adj_of_not_H2 hH2 f hv hzS_f hzv.symm hvS
        (fun i ↦ by rw [hk']; fin_cases i <;> decide))
    · exact not_H3_of_two hH3 hcf f hv hzS_f hzv.symm hvS
        (fun i ↦ by rw [hk']; fin_cases i <;> decide)
    · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
      exact not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv _)
        (fun i ↦ by rw [hf']; exact hzS_f _) hzv.symm
        (fun i ↦ by rw [hf', hvS]; fin_cases i <;> decide)
        (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)
    · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
      exact hnz_v (adj_of_not_H2 hH2 f' (fun i ↦ by rw [hf']; exact hv _)
        (fun i ↦ by rw [hf']; exact hzS_f _) hzv.symm
        (fun i ↦ by rw [hf', hvS]; fin_cases i <;> decide)
        (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide))

/-- Exclusion of a `{0, 2}`-neighbor together with a distance-2 pendant off a `{1, 3}`-neighbor. -/
theorem not_S13_dist2 {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) (hH2 : IsEmpty (graphH2 ↪g H)) (hL4 : IsEmpty (graphL4 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {v₁ v₂ w₂ : V}
    (hv₁ : ∀ i : Fin 5, f i ≠ v₁) (hv₂ : ∀ i : Fin 5, f i ≠ v₂) (hw₂ : ∀ i : Fin 5, f i ≠ w₂)
    (hw₂S : ∀ i : Fin 5, ¬ H.Adj w₂ (f i)) (hv₁₂ : v₁ ≠ v₂) (hw₂v₂ : H.Adj w₂ v₂)
    (hv₁S : ∀ i : Fin 5, H.Adj v₁ (f i) ↔ i = 0 ∨ i = 2)
    (hv₂S : ∀ i : Fin 5, H.Adj v₂ (f i) ↔ i = 1 ∨ i = 3) : False := by
  have hv₁₂_adj : H.Adj v₁ v₂ := adj_of_not_H2 hH2 f hv₁ hv₂ hv₁₂ hv₁S hv₂S
  have hnv2 : ¬ H.Adj (f 2) v₂ := fun h ↦ by
    rcases (hv₂S 2).mp h.symm with e | e <;> exact absurd e (by decide)
  obtain ⟨g, hg⟩ := c5_rev_emb f 3
  obtain ⟨g', hg'⟩ := c5_rot_emb g (fun i h ↦ hv₂ (3 - i) (hg i ▸ h.symm))
    (fun i ↦ by rw [hg, hv₂S]; fin_cases i <;> decide)
  obtain ⟨g'', hg''⟩ := c5_rev_emb g' 1
  have hf_val : ∀ i : Fin 5, g'' i = ![f 3, v₂, f 1, f 0, f 4] i := fun i ↦ by
    fin_cases i <;> simp [hg'', hg', hg]
  refine not_L4_of_nonadj hL4 g''
    (fun i h ↦ by
      rw [hf_val] at h; fin_cases i <;> dsimp at h <;>
        first | exact hv₂ 2 h.symm | exact absurd (f.injective h) (by decide))
    (fun i h ↦ by
      rw [hf_val] at h; fin_cases i <;> dsimp at h <;>
        first | exact hv₁₂ h.symm | exact hv₁ _ h)
    (fun i h ↦ by
      rw [hf_val] at h; fin_cases i <;> dsimp at h <;>
        first | exact hw₂v₂.ne h.symm | exact hw₂ _ h)
    (hv₁ 2) (hw₂ 2) (fun h ↦ hw₂S 0 (h ▸ (hv₁S 0).mpr (.inl rfl)))
    (fun i ↦ by
      rw [hf_val]; fin_cases i <;> dsimp
      · exact iff_of_true (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 5).Adj 2 3))
          (by decide)
      · exact iff_of_false (fun h ↦ hnv2 h) (by decide)
      · exact iff_of_true (f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 5).Adj 2 1))
          (by decide)
      · exact iff_of_false (fun h ↦
          absurd (f.map_rel_iff.mp h) (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 2 0))
          (by decide)
      · exact iff_of_false (fun h ↦
          absurd (f.map_rel_iff.mp h) (by decide : ¬ (SimpleGraph.cycleGraph 5).Adj 2 4))
          (by decide))
    (fun i ↦ by rw [hf_val]; fin_cases i <;> simp [hv₁S, hv₁₂_adj])
    ((hv₁S 2).mpr (.inr rfl)).symm
    (fun i ↦ by rw [hf_val]; fin_cases i <;> simp [hw₂S, hw₂v₂])
    (fun h ↦ hw₂S 2 h.symm) (fun h ↦ not_tri hcf hv₁₂_adj hw₂v₂.symm h)

private lemma c5_dist_le_two {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hJ1 : IsEmpty (graphJ1 ↪g H)) (hcf : H.CliqueFree 3)
    (f : SimpleGraph.cycleGraph 5 ↪g H) (v : V) (hv : ∀ i : Fin 5, f i ≠ v) :
    (∃ i : Fin 5, H.Adj v (f i)) ∨
      (∃ w : V, (∀ i : Fin 5, f i ≠ w) ∧ (∃ i : Fin 5, H.Adj w (f i)) ∧ H.Adj v w) := by
  by_cases h1 : ∃ i : Fin 5, H.Adj v (f i)
  · exact .inl h1
  · right
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ H.dist v (f i))
    have hmin_le : ∀ i : Fin 5, H.dist v (f i₀) ≤ H.dist v (f i) := fun i ↦
      hi₀ ▸ Finset.inf'_le _ (Finset.mem_univ i)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v (f i₀)
    have hp_ge2 : 2 ≤ p.length := by
      have hp0 : p.length ≠ 0 := fun h0 ↦ hv i₀ (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      have hp1 : p.length ≠ 1 := fun h1' ↦
        h1 ⟨i₀, SimpleGraph.dist_eq_one_iff_adj.mp (hp.symm.trans h1')⟩
      omega
    by_cases hp2 : p.length = 2
    · let w := p.getVert 1
      have hvw : H.Adj v w := by simpa [w] using p.adj_getVert_succ (show 0 < p.length by omega)
      have hwf : H.Adj w (f i₀) := by
        have h := p.adj_getVert_succ (show 1 < p.length by omega)
        rwa [show (1 + 1 : ℕ) = p.length by omega, p.getVert_length] at h
      exact ⟨w, fun i hfi ↦ h1 ⟨i, hfi ▸ hvw⟩, ⟨i₀, hwf⟩, hvw⟩
    · exfalso
      let L := p.length
      have hL3 : 3 ≤ L := by omega
      let w₁ := p.getVert (L - 3); let w₂ := p.getVert (L - 2); let w₃ := p.getVert (L - 1)
      have h12 : H.Adj w₁ w₂ := by
        have h := p.adj_getVert_succ (show L - 3 < L by omega)
        rwa [show L - 3 + 1 = L - 2 by omega] at h
      have h23 : H.Adj w₂ w₃ := by
        have h := p.adj_getVert_succ (show L - 2 < L by omega)
        rwa [show L - 2 + 1 = L - 1 by omega] at h
      have h3f : H.Adj w₃ (f i₀) := by
        have h := p.adj_getVert_succ (show L - 1 < L by omega)
        rwa [show L - 1 + 1 = p.length by omega, p.getVert_length] at h
      have hdist_gv : ∀ k ≤ L, H.dist v (p.getVert k) = k ∧
          H.dist (p.getVert k) (f i₀) = L - k := fun k hk ↦ by
        have h1d : H.dist v (p.getVert k) ≤ k :=
          (SimpleGraph.dist_le (p.take k)).trans_eq (by simp [show k ≤ p.length from hk])
        have h2d : H.dist (p.getVert k) (f i₀) ≤ L - k :=
          (SimpleGraph.dist_le (p.drop k)).trans_eq (by simp [L])
        have htri :=
          SimpleGraph.Connected.dist_triangle hconn (u := v) (v := p.getVert k) (w := f i₀)
        omega
      have hnoS : ∀ k ∈ [L - 3, L - 2], ∀ i : Fin 5, ¬ H.Adj (p.getVert k) (f i) :=
        fun k hk i hadj ↦ by
          have hkL : k ≤ L - 2 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl <;> omega
          have htr :=
            SimpleGraph.Connected.dist_triangle hconn (u := v) (v := p.getVert k) (w := f i)
          have h1' : H.dist (p.getVert k) (f i) ≤ 1 := SimpleGraph.dist_le hadj.toWalk
          have h2' := (hdist_gv k (by omega)).1; have h3' := hp ▸ hmin_le i; omega
      have hwS : ∀ k ∈ [L - 3, L - 2, L - 1], ∀ i : Fin 5, f i ≠ p.getVert k :=
        fun k hk i h ↦ by
          have hkL : k ≤ L - 1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl <;> omega
          have h1' := (hdist_gv k (by omega)).1; have h2' := hp ▸ hmin_le i
          rw [← h] at h1'; omega
      have hw₁S : ∀ i : Fin 5, ¬ H.Adj w₁ (f i) := hnoS _ (by simp)
      have hw₂S : ∀ i : Fin 5, ¬ H.Adj w₂ (f i) := hnoS _ (by simp)
      have hn13 : ¬ H.Adj w₁ w₃ := fun hadj ↦ by
        have htr := SimpleGraph.Connected.dist_triangle hconn (u := w₁) (v := w₃) (w := f i₀)
        have h1' : H.dist w₁ w₃ ≤ 1 := SimpleGraph.dist_le hadj.toWalk
        have h2' : H.dist w₃ (f i₀) ≤ 1 := SimpleGraph.dist_le h3f.toWalk
        have h3' := (hdist_gv (L - 3) (by omega)).2
        dsimp only [w₁, w₃] at h1' h2' htr; omega
      have hw₁₃ : w₁ ≠ w₃ := fun h ↦ by
        have h1' := (hdist_gv (L - 3) (by omega)).1; have h2' := (hdist_gv (L - 1) (by omega)).1
        dsimp only [w₁, w₃] at h; rw [h] at h1'; omega
      obtain ⟨k, hk⟩ := c5_dist_two_neighbor_deg2 hcf hJ1 f (hwS _ (by simp)) (hwS _ (by simp))
        hw₂S h23 ⟨i₀, h3f⟩
      obtain ⟨f', hf'⟩ := c5_shift_emb f k
      obtain ⟨g, hg⟩ := c5_rot_emb f' (fun i h ↦ hwS (L - 1) (by simp) _ (hf' i ▸ h.symm))
        (fun i ↦ by rw [hf']; exact hk i)
      exact not_J1_of_pendant2 hJ1 g
        (fun i h ↦ by
          rw [hg] at h; fin_cases i <;> dsimp at h
          · exact h23.ne h.symm
          · exact hwS (L - 2) (by simp) _ (hf' 0 ▸ h)
          · exact hwS (L - 2) (by simp) _ (hf' 4 ▸ h)
          · exact hwS (L - 2) (by simp) _ (hf' 3 ▸ h)
          · exact hwS (L - 2) (by simp) _ (hf' 2 ▸ h))
        (fun i h ↦ by
          rw [hg] at h; fin_cases i <;> dsimp at h
          · exact hw₁₃ h.symm
          · exact hwS (L - 3) (by simp) _ (hf' 0 ▸ h)
          · exact hwS (L - 3) (by simp) _ (hf' 4 ▸ h)
          · exact hwS (L - 3) (by simp) _ (hf' 3 ▸ h)
          · exact hwS (L - 3) (by simp) _ (hf' 2 ▸ h))
        h12.symm.ne
        (fun i ↦ by
          rw [hg]; fin_cases i <;> dsimp
          · exact iff_of_true h23 rfl
          · exact iff_of_false (fun h ↦ hw₂S (0 + k) (hf' 0 ▸ h)) (by decide)
          · exact iff_of_false (fun h ↦ hw₂S (4 + k) (hf' 4 ▸ h)) (by decide)
          · exact iff_of_false (fun h ↦ hw₂S (3 + k) (hf' 3 ▸ h)) (by decide)
          · exact iff_of_false (fun h ↦ hw₂S (2 + k) (hf' 2 ▸ h)) (by decide))
        h12.symm
        (fun i ↦ by
          rw [hg]; fin_cases i <;> dsimp
          · exact fun h ↦ hn13 h
          · exact fun h ↦ hw₁S (0 + k) (hf' 0 ▸ h)
          · exact fun h ↦ hw₁S (4 + k) (hf' 4 ▸ h)
          · exact fun h ↦ hw₁S (3 + k) (hf' 3 ▸ h)
          · exact fun h ↦ hw₁S (2 + k) (hf' 2 ▸ h))

private lemma dist_two_common_base {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) (hH2 : IsEmpty (graphH2 ↪g H)) (hH3 : IsEmpty (graphH3 ↪g H))
    (hJ1 : IsEmpty (graphJ1 ↪g H)) (hJ2 : IsEmpty (graphJ2 ↪g H))
    (hJ3 : IsEmpty (graphJ3 ↪g H)) (hL1 : IsEmpty (graphL1 ↪g H))
    (hL4 : IsEmpty (graphL4 ↪g H)) (f : SimpleGraph.cycleGraph 5 ↪g H)
    {w₁ v₁ w₂ v₂ : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : ∀ i : Fin 5, f i ≠ w₁) (hw₂ : ∀ i : Fin 5, f i ≠ w₂)
    (hv₁ : ∀ i : Fin 5, f i ≠ v₁) (hv₂ : ∀ i : Fin 5, f i ≠ v₂)
    (hw₁S : ∀ i : Fin 5, ¬ H.Adj w₁ (f i)) (hw₂S : ∀ i : Fin 5, ¬ H.Adj w₂ (f i))
    (hv₁S : ∀ i : Fin 5, H.Adj v₁ (f i) ↔ i = 0 ∨ i = 2)
    (hw₁v₁ : H.Adj w₁ v₁) (hw₂v₂ : H.Adj w₂ v₂) (hv₂_ex : ∃ i : Fin 5, H.Adj v₂ (f i)) :
    (∀ i : Fin 5, H.Adj v₂ (f i) ↔ i = 0 ∨ i = 2) ∧ v₁ ≠ v₂ ∧
      ¬ H.Adj v₁ v₂ ∧ ¬ H.Adj w₁ v₂ ∧ ¬ H.Adj w₂ v₁ ∧ ¬ H.Adj w₁ w₂ := by
  obtain ⟨d, hd⟩ := c5_dist_two_neighbor_deg2 hcf hJ1 f hw₂ hv₂ hw₂S hw₂v₂ hv₂_ex
  have hd' : ∀ j : Fin 5, H.Adj v₂ (f j) ↔ j - d = 0 ∨ j - d = 2 := fun j ↦ by
    simpa using hd (j - d)
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by
    subst h
    exact not_J2_of_two_pendants hJ2 hcf f hv₁ hw₁ hw₂ hw₁v₁.ne' hw₂v₂.ne' hw₁₂
      hv₁S hw₁v₁.symm hw₂v₂.symm hw₁S hw₂S
  have hv₂S : ∀ i : Fin 5, H.Adj v₂ (f i) ↔ i = 0 ∨ i = 2 := by
    fin_cases d
    · exact fun i ↦ by simpa using hd i
    · exact absurd (not_S13_dist2 hcf hH2 hL4 f hv₁ hv₂ hw₂ hw₂S hv₁₂ hw₂v₂ hv₁S
        (fun i ↦ by rw [hd']; fin_cases i <;> decide)) False.elim
    · exact absurd (not_H3_of_two hH3 hcf f hv₁ hv₂ hv₁₂ hv₁S
        (fun i ↦ by rw [hd']; fin_cases i <;> decide)) False.elim
    · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
      exact absurd (not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv₁ _)
        (fun i ↦ by rw [hf']; exact hv₂ _) hv₁₂
        (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
        (fun i ↦ by rw [hf', hd']; fin_cases i <;> decide)) False.elim
    · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
      exact absurd (not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hv₁ _)
        (fun i ↦ by rw [hf']; exact hv₂ _) (fun i ↦ by rw [hf']; exact hw₂ _)
        (fun i ↦ by rw [hf']; exact hw₂S _) hv₁₂ hw₂v₂
        (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
        (fun i ↦ by rw [hf', hd']; fin_cases i <;> decide)) False.elim
  have hnv₁₂ : ¬ H.Adj v₁ v₂ := fun hadj ↦
    not_tri hcf ((hv₁S 0).mpr (.inl rfl)) ((hv₂S 0).mpr (.inl rfl)).symm hadj
  have hnw₁v₂ : ¬ H.Adj w₁ v₂ := fun hadj ↦
    c5_dist_two_unique_neighbor hcf hH2 hH3 hJ1 hL1 f hw₁ hv₁ hw₁S hv₁S
      hw₁v₁ hadj hv₁₂.symm ⟨0, (hv₂S 0).mpr (.inl rfl)⟩
  have hnw₂v₁ : ¬ H.Adj w₂ v₁ := fun hadj ↦
    c5_dist_two_unique_neighbor hcf hH2 hH3 hJ1 hL1 f hw₂ hv₂ hw₂S hv₂S
      hw₂v₂ hadj hv₁₂ ⟨0, (hv₁S 0).mpr (.inl rfl)⟩
  have hnw₁₂ : ¬ H.Adj w₁ w₂ := fun hadj ↦
    not_J3_of_two_dist2 hJ3 f hv₁ hv₂ hw₁ hw₂ hv₁₂ hw₁v₁.ne
      (fun h ↦ hw₁S 0 (h ▸ (hv₂S 0).mpr (.inl rfl)))
      (fun h ↦ hw₂S 0 (h ▸ (hv₁S 0).mpr (.inl rfl))) hw₂v₂.ne hw₁₂
      hv₁S hv₂S hnv₁₂ hw₁v₁ hw₂v₂ hnw₁v₂ hnw₂v₁ hw₁S hw₂S hadj
  exact ⟨hv₂S, hv₁₂, hnv₁₂, hnw₁v₂, hnw₂v₁, hnw₁₂⟩

/-- Around any induced `5`-cycle `f` in `H := nonIsolatedInduce G` (when `Even m`, `258 ≤ m`,
`IsSpectralExtremal m G`):
(1) every `v ∉ S` has at most `2` neighbors in `S` (`0`, `1`, or `2` non-adjacent ones);
(2) every `v ∉ S` has distance `≤ 2` to `S`;
(3) at most one vertex `w₂ ∉ S` has no neighbor in `S`. -/
theorem claim_4_2_dist_le_two_and_at_most_one_dist_two {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m)
    (hG : IsSpectralExtremal m G) (f : SimpleGraph.cycleGraph 5 ↪g nonIsolatedInduce G) :
    let H := nonIsolatedInduce G
    (∀ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) →
      (∀ i : Fin 5, ¬ H.Adj v (f i)) ∨
        (∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0) ∨
        (∃ k : Fin 5, ∀ i : Fin 5, H.Adj v (f (i + k)) ↔ i = 0 ∨ i = 2)) ∧
    (∀ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) →
      (∃ i : Fin 5, H.Adj v (f i)) ∨
        (∃ w : nonIsolatedSet G,
          (∀ i : Fin 5, f i ≠ w) ∧ (∃ i : Fin 5, H.Adj w (f i)) ∧ H.Adj v w)) ∧
    (∀ w₁ w₂ : nonIsolatedSet G,
      (∀ i : Fin 5, f i ≠ w₁) → (∀ i : Fin 5, ¬ H.Adj w₁ (f i)) →
      (∀ i : Fin 5, f i ≠ w₂) → (∀ i : Fin 5, ¬ H.Adj w₂ (f i)) → w₁ = w₂) := by
  classical
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  have hH_conn := nonIsolatedInduce_connected_of_isSpectralExtremal hm_even (by omega) hG
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hcf, _, hm_eq⟩
  obtain ⟨_, hH2, hH3⟩ := lem_H123 hm_even hm hH_ext
  obtain ⟨hJ1, hJ2, hJ3, _⟩ := lem_J1234 hm_even hm hH_ext
  obtain ⟨hL1, _, hL4⟩ := lem_L124 hm_even hm hH_ext
  refine ⟨fun v _ ↦ c5_nbr_class hcf f, fun v hv ↦ c5_dist_le_two hH_conn hJ1 hcf f v hv, ?_⟩
  intro w₁ w₂ hw₁ hw₁S hw₂ hw₂S
  by_contra hw₁₂
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hH_conn.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨v₁, hv₁_f, hv₁S_ex, hw₁v₁⟩ :=
    (c5_dist_le_two hH_conn hJ1 hcf f w₁ hw₁).resolve_left (fun ⟨i, hi⟩ ↦ hw₁S i hi)
  obtain ⟨v₂, hv₂_f, hv₂S_ex, hw₂v₂⟩ :=
    (c5_dist_le_two hH_conn hJ1 hcf f w₂ hw₂).resolve_left (fun ⟨i, hi⟩ ↦ hw₂S i hi)
  obtain ⟨k₁, hk₁⟩ := c5_dist_two_neighbor_deg2 hcf hJ1 f hw₁ hv₁_f hw₁S hw₁v₁ hv₁S_ex
  obtain ⟨f₀, hf₀⟩ := c5_shift_emb f k₁
  have hw₁' : ∀ i : Fin 5, f₀ i ≠ w₁ := fun i ↦ by rw [hf₀]; exact hw₁ _
  have hw₂' : ∀ i : Fin 5, f₀ i ≠ w₂ := fun i ↦ by rw [hf₀]; exact hw₂ _
  have hv₁' : ∀ i : Fin 5, f₀ i ≠ v₁ := fun i ↦ by rw [hf₀]; exact hv₁_f _
  have hv₂' : ∀ i : Fin 5, f₀ i ≠ v₂ := fun i ↦ by rw [hf₀]; exact hv₂_f _
  have hw₁S' : ∀ i : Fin 5, ¬ H.Adj w₁ (f₀ i) := fun i ↦ by rw [hf₀]; exact hw₁S _
  have hw₂S' : ∀ i : Fin 5, ¬ H.Adj w₂ (f₀ i) := fun i ↦ by rw [hf₀]; exact hw₂S _
  have hv₁S' : ∀ i : Fin 5, H.Adj v₁ (f₀ i) ↔ i = 0 ∨ i = 2 := fun i ↦ by rw [hf₀]; exact hk₁ i
  obtain ⟨hv₂S', hv₁₂, hnv₁₂, hnw₁v₂, hnw₂v₁, _⟩ :=
    dist_two_common_base hcf hH2 hH3 hJ1 hJ2 hJ3 hL1 hL4 f₀ hw₁₂ hw₁' hw₂' hv₁' hv₂'
      hw₁S' hw₂S' hv₁S' hw₁v₁ hw₂v₂
      (let ⟨i, hi⟩ := hv₂S_ex; ⟨i - k₁, by rw [hf₀, sub_add_cancel]; exact hi⟩)
  have huniq : ∀ {w v : nonIsolatedSet G}, (∀ i : Fin 5, f₀ i ≠ w) →
      (∀ i : Fin 5, f₀ i ≠ v) → (∀ i : Fin 5, ¬ H.Adj w (f₀ i)) →
      (∀ i : Fin 5, H.Adj v (f₀ i) ↔ i = 0 ∨ i = 2) → H.Adj w v →
      ∀ z : nonIsolatedSet G, H.Adj w z → z = v := by
    intro w v hw_f hv_f hwS hvS hwv z hwz
    by_contra hzv
    have hz_f : ∀ i : Fin 5, f₀ i ≠ z := fun i h ↦ hwS i (h ▸ hwz)
    rcases c5_dist_le_two hH_conn hJ1 hcf f₀ z hz_f with hzd | ⟨v_z, hv_z, hv_zS, hzv_z⟩
    · exact c5_dist_two_unique_neighbor hcf hH2 hH3 hJ1 hL1 f₀ hw_f hv_f hwS hvS hwv hwz hzv hzd
    · have hzS : ∀ i : Fin 5, ¬ H.Adj z (f₀ i) := fun i hadj ↦
        c5_dist_two_unique_neighbor hcf hH2 hH3 hJ1 hL1 f₀ hw_f hv_f hwS hvS hwv hwz hzv ⟨i, hadj⟩
      exact (dist_two_common_base hcf hH2 hH3 hJ1 hJ2 hJ3 hL1 hL4 f₀ hwz.ne hw_f hz_f hv_f hv_z
        hwS hzS hvS hwv hzv_z hv_zS).2.2.2.2.2 hwz
  have hrot : ∀ {u v w : nonIsolatedSet G}, w ≠ u →
      (∀ i : Fin 5, f₀ i ≠ w) → H.Adj w v → ¬ H.Adj w u → x v ≤ x u →
      (∀ z, H.Adj w z → z = v) → False := fun {u v w} hwu hw_f hwv hnwu hvu hw_uniq ↦ by
    let H' := H.rotateEdges u v {w}
    have hS : ({w} : Set (nonIsolatedSet G)) ⊆ H.neighborSet v \ insert u (H.neighborSet u) := by
      rintro z rfl
      exact ⟨hwv.symm, fun h ↦ h.elim hwu (fun h1 ↦ hnwu h1.symm)⟩
    have hρ_lt := SimpleGraph.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hvu hS ⟨w, rfl⟩
    have hm_H' : H'.edgeFinset.card = m := (H.rotateEdges_card_edgeFinset u v {w}).trans hm_eq
    have hdeg1 : ∀ z, H'.Adj w z → z = u := fun z h ↦ by
      rw [SimpleGraph.rotateEdges_adj] at h
      rcases h with ⟨hwz, hndel⟩ | ⟨hwu', _⟩ | ⟨rfl, _⟩
      · obtain rfl := hw_uniq z hwz
        exact absurd (Or.inr ⟨rfl, rfl, hwv.symm, hwu, fun h ↦ hnwu h.symm⟩) hndel
      · exact absurd hwu' hwu
      · rfl
    have hcf_H' : H'.CliqueFree 3 := fun t ht ↦ by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.2
      have h1 := ht.1 (by simp) (by simp) hab
      have h2 := ht.1 (by simp) (by simp) hbc
      have h3 := ht.1 (by simp) (by simp) hac
      have hnw : a ≠ w ∧ b ≠ w ∧ c ≠ w :=
        ⟨fun ha ↦ hbc ((hdeg1 b (ha ▸ h1)).trans (hdeg1 c (ha ▸ h3)).symm),
         fun hb ↦ hac ((hdeg1 a (hb ▸ h1.symm)).trans (hdeg1 c (hb ▸ h2)).symm),
         fun hc ↦ hab ((hdeg1 a (hc ▸ h3.symm)).trans (hdeg1 b (hc ▸ h2.symm)).symm)⟩
      have fold : ∀ {p q}, p ≠ w → q ≠ w → H'.Adj p q → H.Adj p q := fun hpw hqw hpq ↦ by
        rw [SimpleGraph.rotateEdges_adj] at hpq
        rcases hpq with ⟨h, _⟩ | ⟨_, hqw', _⟩ | ⟨_, hpw', _⟩
        exacts [h, absurd hqw' hqw, absurd hpw' hpw]
      exact not_tri hcf (fold hnw.1 hnw.2.1 h1) (fold hnw.2.1 hnw.2.2 h2) (fold hnw.1 hnw.2.2 h3)
    have hnb_H' : ¬ H'.IsBipartite := fun ⟨col⟩ ↦
      SimpleGraph.not_isBipartite_cycleGraph_odd 1 ⟨col.comp ⟨f₀, fun {i j} hij ↦ by
        rw [SimpleGraph.rotateEdges_adj]; left; refine ⟨f₀.map_rel_iff.mpr hij, ?_⟩
        rintro (⟨_, hjw, _⟩ | ⟨_, hiw, _⟩)
        exacts [hw_f j hjw, hw_f i hiw]⟩⟩
    exact hρ_lt.not_ge (hH_ext.adjSpectralRadius_le H'
      ((isTriangleFreeNonBipartiteOfSize_iff m H').mpr ⟨hcf_H', hnb_H', hm_H'⟩))
  rcases le_total (x v₂) (x v₁) with hv21 | hv12
  · exact hrot (fun h ↦ hw₂S' 0 (by rw [h]; exact (hv₁S' 0).mpr (.inl rfl))) hw₂' hw₂v₂ hnw₂v₁
      hv21 (huniq hw₂' hv₂' hw₂S' hv₂S' hw₂v₂)
  · exact hrot (fun h ↦ hw₁S' 0 (by rw [h]; exact (hv₂S' 0).mpr (.inl rfl))) hw₁' hw₁v₁ hnw₁v₂
      hv12 (huniq hw₁' hv₁' hw₁S' hv₁S' hw₁v₁)



end Papers.arxiv_2304_00716
