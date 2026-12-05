module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02981.ExpanderAndIndependence

/-!
# Normalized Laplacian Lower Bounds on Graph Toughness and Brouwer's Bound

This module establishes the main normalized Laplacian lower bound on Chvátal's toughness $\tau_G$
for connected finite simple graphs and its specialization to Brouwer's $d / \lambda - 1$ bound for
connected $d$-regular graphs, formalizing `arXiv:2301.02981v1` under standard Lean axioms:

1. **Balanced component bipartition (`compCount_le_card_sdiff_compVerts_iff`,
   `exists_component_bipartition_ge_compCount`)**: characterizes when removing a component $c_0$
   from $V \setminus S$ leaves at least $\omega_{G - S}$ vertices, and proves the subset-sum
   component bipartition guaranteeing disjoint unions $R \cup T = V \setminus S$ with
   $e_{R, T} = 0$ and $|R|, |T| \ge \omega_{G - S}$ whenever $|V \setminus S| \ge 2 \omega_{G - S}
   + 1$ and no $\omega_{G - S} - 1$ distinct components all have cardinality $1$.
2. **Degree and normalized Laplacian lower bounds on toughness (`minDegree_pos_of_connected`,
   `maxDegree_pos_of_connected`, `one_div_maxDegree_le_toughness`,
   `degree_sum_div_le_toughness`, `normLap_shift_bound_le_toughness`,
   `realToughness_ge_max_degree_normLap_bounds`, `toughness_ge_max_degree_normLap_bounds`)**:
   proves strict positivity of $\delta_G$, $\Delta_G$, and $\xi$ on nontrivial connected graphs,
   and proves all three lower bounds
   $$\tau_G \ge \max\left\{\frac{1}{\Delta_G},\; \frac{\Delta_G + \delta_G}{\Delta_G n},\;
     \frac{\delta_G (\xi + 1)}{\Delta_G \xi} - 2\right\}$$
   both in `EReal` (unconditionally for all connected graphs on at least two vertices, including
   complete graphs where $\tau_{K_n} = \infty$) and in `ℝ` via `realToughness` when $G \ne \top$.
3. **Brouwer's toughness bound for regular graphs (`adjSpectralSecondMax`,
   `normLapSpectralShift_eq_of_isRegularOfDegree`,
   `toughness_ge_brouwer_bound_of_isRegularOfDegree`)**: defines
   $\lambda = \max\{|\lambda_2^G|, |\lambda_n^G|\}$, proves $d > 0$, $\lambda > 0$, and
   $\xi = \lambda / d$ on connected $d$-regular graphs, and deduces $\tau_G \ge d / \lambda - 1$.
4. **Concrete intended-domain witness (`cycleGraph_four_toughness_witness`)**: verifies all
   hypotheses, spectral invariants, exact toughness $\tau_{C_4} = 1$, and the explicit lower bound
   $1 / 2 \le \tau_{C_4}$ on the 4-cycle $C_4$.

## Main declarations

- **Component partition infrastructure and balanced bipartition**:
  - `Papers.arxiv_2301_02981.compCount_le_card_sdiff_compVerts_iff`
  - `Papers.arxiv_2301_02981.exists_component_bipartition_ge_compCount`
  - `Papers.arxiv_2301_02981.exists_component_bipartition_ge_compCount_of_not_singleton`
- **Degree positivity and individual cut/toughness bounds**:
  - `Papers.arxiv_2301_02981.minDegree_pos_of_connected`
  - `Papers.arxiv_2301_02981.maxDegree_pos_of_connected`
  - `Papers.arxiv_2301_02981.one_div_maxDegree_le_realToughness`
  - `Papers.arxiv_2301_02981.one_div_maxDegree_le_toughness`
  - `Papers.arxiv_2301_02981.degree_sum_div_le_realToughness`
  - `Papers.arxiv_2301_02981.degree_sum_div_le_toughness`
  - `Papers.arxiv_2301_02981.normLap_shift_bound_le_realToughness`
  - `Papers.arxiv_2301_02981.normLap_shift_bound_le_toughness`
  - `Papers.arxiv_2301_02981.realToughness_ge_max_degree_normLap_bounds`
  - `Papers.arxiv_2301_02981.toughness_ge_max_degree_normLap_bounds`
- **Brouwer's regular-graph specialization**:
  - `Papers.arxiv_2301_02981.adjSpectralSecondMax`
  - `Papers.arxiv_2301_02981.adjSpectralSecondMax_def`
  - `Papers.arxiv_2301_02981.degree_pos_of_connected_of_isRegularOfDegree`
  - `Papers.arxiv_2301_02981.adjSpectralSecondMax_pos`
  - `Papers.arxiv_2301_02981.normLapSpectralShift_eq_of_isRegularOfDegree`
  - `Papers.arxiv_2301_02981.realToughness_ge_brouwer_bound_of_isRegularOfDegree`
  - `Papers.arxiv_2301_02981.toughness_ge_brouwer_bound_of_isRegularOfDegree`
- **Concrete witness**:
  - `Papers.arxiv_2301_02981.cycleGraph_four_toughness_witness`

## Source correspondence

Corresponds to `main.tex`:
- Section 1, Theorem 1.1 (`\label{thm:Main1}`, lines 121–127) and Section 3 proof (lines 247–368):
  `realToughness_ge_max_degree_normLap_bounds` and `toughness_ge_max_degree_normLap_bounds`
  (with individual bounds `one_div_maxDegree_le_toughness`, `degree_sum_div_le_toughness`, and
  `normLap_shift_bound_le_toughness`).
- Section 1, Brouwer's toughness conjecture specialization (lines 129–131):
  `adjSpectralSecondMax`, `normLapSpectralShift_eq_of_isRegularOfDegree`,
  `realToughness_ge_brouwer_bound_of_isRegularOfDegree`, and
  `toughness_ge_brouwer_bound_of_isRegularOfDegree`.
- Section 3, Claim 1 (`\label{claim:1}`, lines 309–314):
  `exists_component_bipartition_ge_compCount` and
  `exists_component_bipartition_ge_compCount_of_not_singleton`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02981

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Connected-Component Vertex Sets and Balanced Component Bipartition -/

/-- Two adjacent vertices outside `S` belong to the same connected component of `G - S`. -/
private lemma compVerts_eq_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} {c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent}
    (hu : u ∈ compVerts G S c) (hv : v ∉ S) (hadj : G.Adj u v) :
    v ∈ compVerts G S c := by
  obtain ⟨huS, huc⟩ := mem_compVerts_iff.mp hu
  refine mem_compVerts_iff.mpr ⟨hv, ?_⟩
  have hreach : (G.induce ((S : Set V)ᶜ)).Reachable ⟨v, hv⟩ ⟨u, huS⟩ :=
    Adj.reachable hadj.symm
  exact (ConnectedComponent.sound hreach).trans huc

private lemma sdiff_compVerts_eq_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (c₀ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent)
    {s : Finset (G.induce ((S : Set V)ᶜ)).ConnectedComponent}
    (hs : ∀ c, c ∈ s ↔ c ≠ c₀) :
    (Sᶜ : Finset V) \ compVerts G S c₀ = s.biUnion (compVerts G S) := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_biUnion, hs, mem_compVerts_iff]
  constructor
  · rintro ⟨hv, hnot⟩
    refine ⟨(G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩, ?_, hv, rfl⟩
    intro heq
    exact hnot ⟨hv, heq⟩
  · rintro ⟨c, hne, hv, rfl⟩
    exact ⟨hv, fun ⟨_, heq⟩ ↦ hne heq⟩

/-- For a fixed component `c₀` of `G - S`, the remaining vertices `(Sᶜ \ compVerts G S c₀)` have
cardinality at least `compCount G S` if and only if some other component `c ≠ c₀` has cardinality
at least `2`. -/
theorem compCount_le_card_sdiff_compVerts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V}
    (c₀ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    compCount G S ≤ ((Sᶜ : Finset V) \ compVerts G S c₀).card ↔
      ∃ c ≠ c₀, 2 ≤ (compVerts G S c).card := by
  let _ : Fintype (G.induce ((S : Set V)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (G.induce ((S : Set V)ᶜ)).ConnectedComponent := Classical.decEq _
  rw [sdiff_compVerts_eq_biUnion G S c₀ (s := Finset.univ.erase c₀) (fun c ↦ by simp),
    card_biUnion_compVerts, compCount_eq_fintype_card]
  have herase_card : (Finset.univ.erase c₀).card + 1 =
      Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ c₀)
  have hones : ∑ _c ∈ Finset.univ.erase c₀, 1 = (Finset.univ.erase c₀).card := by simp
  constructor
  · intro hle
    by_contra hall
    push Not at hall
    have hsum_le : ∑ c ∈ Finset.univ.erase c₀, (compVerts G S c).card ≤
        (Finset.univ.erase c₀).card := by
      rw [← hones]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hlt := hall c (Finset.ne_of_mem_erase hc)
      omega
    omega
  · rintro ⟨c₁, hc₁_ne, hc₁_ge⟩
    have hc₁_mem : c₁ ∈ Finset.univ.erase c₀ :=
      Finset.mem_erase.mpr ⟨hc₁_ne, Finset.mem_univ c₁⟩
    have hrest : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, 1 ≤
        ∑ c ∈ (Finset.univ.erase c₀).erase c₁, (compVerts G S c).card :=
      Finset.sum_le_sum fun c _ ↦ card_compVerts_pos G S c
    have hsplit := Finset.sum_erase_add (Finset.univ.erase c₀)
      (fun c ↦ (compVerts G S c).card) hc₁_mem
    have hcard_er2 := Finset.card_erase_add_one hc₁_mem
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrest
    omega

/-- Any complementary pair `(I, J)` of connected-component subsets of `G - S` induces a vertex
bipartition `(R, T)` of `Sᶜ` with zero interedges between `R` and `T`. -/
private lemma compBipartition_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {I J : Finset (G.induce ((S : Set V)ᶜ)).ConnectedComponent}
    (hIJ_disj : Disjoint I J)
    (hIJ_all : ∀ c, c ∈ I ∨ c ∈ J) :
    let R := I.biUnion (compVerts G S)
    let T := J.biUnion (compVerts G S)
    R ∪ T = Sᶜ ∧ Disjoint R T ∧ G.interedges R T = ∅ ∧
      R.card = ∑ c ∈ I, (compVerts G S c).card ∧
      T.card = ∑ c ∈ J, (compVerts G S c).card := by
  intro R T
  have hunion : R ∪ T = Sᶜ := by
    ext v
    simp only [R, T, Finset.mem_union, Finset.mem_biUnion, mem_compVerts_iff, Finset.mem_compl]
    constructor
    · rintro (⟨_, _, hv, _⟩ | ⟨_, _, hv, _⟩) <;> exact hv
    · intro hv
      rcases hIJ_all ((G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩) with hI | hJ
      · exact Or.inl ⟨_, hI, hv, rfl⟩
      · exact Or.inr ⟨_, hJ, hv, rfl⟩
  have hdisj : Disjoint R T := by
    refine Finset.disjoint_left.mpr fun v hvR hvT ↦ ?_
    obtain ⟨c₁, hc₁, hv₁⟩ := Finset.mem_biUnion.mp hvR
    obtain ⟨c₂, hc₂, hv₂⟩ := Finset.mem_biUnion.mp hvT
    have hne : c₁ ≠ c₂ := fun heq ↦ Finset.disjoint_left.mp hIJ_disj hc₁ (heq ▸ hc₂)
    exact Finset.disjoint_left.mp (disjoint_compVerts_of_ne hne) hv₁ hv₂
  have hinter : G.interedges R T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hpR, hpT, hadj⟩ := G.mem_interedges_iff.mp hp
    obtain ⟨c₁, hc₁, hu⟩ := Finset.mem_biUnion.mp hpR
    obtain ⟨c₂, hc₂, hv⟩ := Finset.mem_biUnion.mp hpT
    have hne : c₁ ≠ c₂ := fun heq ↦ Finset.disjoint_left.mp hIJ_disj hc₁ (heq ▸ hc₂)
    have hmem : p ∈ G.interedges (compVerts G S c₁) (compVerts G S c₂) :=
      G.mem_interedges_iff.mpr ⟨hu, hv, hadj⟩
    rw [interedges_compVerts_eq_empty_of_ne G S hne] at hmem
    exact Finset.notMem_empty p hmem
  exact ⟨hunion, hdisj, hinter, card_biUnion_compVerts G S I, card_biUnion_compVerts G S J⟩

private lemma exists_le_sum_eq_aux {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∀ {K : ℕ}, K ≤ ∑ i ∈ s, d i →
      ∃ d' : ι → ℕ, (∀ i ∈ s, d' i ≤ d i) ∧ ∑ i ∈ s, d' i = K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro K hK
      simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hK
      exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hK]⟩
  | @insert a s ha ih =>
      intro K hK
      rw [Finset.sum_insert ha] at hK
      let x : ℕ := min K (d a)
      have hsub : K - x ≤ ∑ i ∈ s, d i := by
        dsimp [x]
        omega
      obtain ⟨d₀, hd₀_le, hd₀_sum⟩ := ih hsub
      refine ⟨Function.update d₀ a x, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [x]
        · have hne : i ≠ a := by
            rintro rfl
            exact ha his
          rw [Function.update_of_ne hne]
          exact hd₀_le i his
      · rw [Finset.sum_insert ha, Function.update_self]
        have hsum_s : ∑ i ∈ s, Function.update d₀ a x i = ∑ i ∈ s, d₀ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ a := by
              rintro rfl
              exact ha hi
            exact Function.update_of_ne hne _ _
        rw [hsum_s, hd₀_sum]
        dsimp [x]
        omega

/-- Given positive integers `n : ι → ℕ` and a target sum `M` between `Fintype.card ι` and
`∑ i, n i`, there exist positive integers `n' : ι → ℕ` with `n' i ≤ n i` and `∑ i, n' i = M`. -/
private lemma exists_pos_le_sum_eq {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hpos : ∀ i, 0 < n i) {M : ℕ} (hM_ge : Fintype.card ι ≤ M) (hM_le : M ≤ ∑ i, n i) :
    ∃ n' : ι → ℕ, (∀ i, 0 < n' i) ∧ (∀ i, n' i ≤ n i) ∧ ∑ i, n' i = M := by
  let d : ι → ℕ := fun i ↦ n i - 1
  have hones : ∑ _i : ι, 1 = Fintype.card ι := by simp
  have hsum_d : M - Fintype.card ι ≤ ∑ i : ι, d i := by
    have hadd : ∑ i : ι, d i + Fintype.card ι = ∑ i : ι, n i := by
      rw [← hones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; have := hpos i; omega
    omega
  obtain ⟨d', hd'_le, hd'_sum⟩ := exists_le_sum_eq_aux Finset.univ d hsum_d
  refine ⟨fun i ↦ d' i + 1, fun _ ↦ Nat.succ_pos _, fun i ↦ ?_, ?_⟩
  · have h1 := hd'_le i (Finset.mem_univ i)
    have h2 := hpos i
    dsimp only [d] at h1 ⊢
    omega
  · rw [Finset.sum_add_distrib, hd'_sum, hones]
    omega

/-- **Balanced component bipartition**: if `S` is a disconnecting cut of `G` with
`2 * compCount G S + 1 ≤ (Sᶜ).card` and for every component `c₀` of `G - S` the remaining
components have total cardinality at least `compCount G S`, then the components of `G - S` can be
partitioned into two disjoint vertex sets `R` and `T` with `R ∪ T = Sᶜ`, `G.interedges R T = ∅`,
`compCount G S ≤ R.card`, and `compCount G S ≤ T.card`. -/
theorem exists_component_bipartition_ge_compCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : IsDisconnectCut G S)
    (hU : 2 * compCount G S + 1 ≤ (Sᶜ : Finset V).card)
    (hcase2 : ∀ c₀ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
      compCount G S ≤ ((Sᶜ : Finset V) \ compVerts G S c₀).card) :
    ∃ R T : Finset V,
      R ∪ T = Sᶜ ∧
      Disjoint R T ∧
      G.interedges R T = ∅ ∧
      compCount G S ≤ R.card ∧
      compCount G S ≤ T.card := by
  let C := (G.induce ((S : Set V)ᶜ)).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let _ : DecidableEq C := Classical.decEq C
  let ω : ℕ := compCount G S
  have hω_card : ω = Fintype.card C := compCount_eq_fintype_card G S
  have hω2 : 2 ≤ ω := isDisconnectCut_iff.mp hS
  have hC_ne : (Finset.univ : Finset C).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨c_max, _, hc_max⟩ :=
    Finset.exists_max_image Finset.univ (fun c : C ↦ (compVerts G S c).card) hC_ne
  have hsum_all : ∑ c : C, (compVerts G S c).card = (Sᶜ : Finset V).card :=
    sum_card_compVerts_eq_card_compl G S
  have hc_max_ge3 : 3 ≤ (compVerts G S c_max).card := by
    by_contra hlt3
    have hle_sum : ∑ c : C, (compVerts G S c).card ≤ 2 * ω := by
      calc ∑ c : C, (compVerts G S c).card
          ≤ ∑ _c : C, 2 := Finset.sum_le_sum fun c _ ↦ by
            have := hc_max c (Finset.mem_univ c); omega
        _ = 2 * ω := by rw [Finset.sum_const, Finset.card_univ, ← hω_card, smul_eq_mul, mul_comm]
    omega
  have hsdiff_props : ∀ I : Finset C,
      Disjoint I (Finset.univ \ I) ∧ ∀ c : C, c ∈ I ∨ c ∈ Finset.univ \ I := fun I ↦
    ⟨disjoint_sdiff_self_right, fun c ↦ by
      by_cases hc : c ∈ I
      · exact Or.inl hc
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩)⟩
  by_cases hbig : ω ≤ (compVerts G S c_max).card
  · let I : Finset C := Finset.univ.erase c_max
    obtain ⟨hunion, hdisj, hinter, hRcard, hTcard⟩ :=
      compBipartition_props G S (hsdiff_props I).1 (hsdiff_props I).2
    refine ⟨I.biUnion (compVerts G S), (Finset.univ \ I).biUnion (compVerts G S),
      hunion, hdisj, hinter, ?_, ?_⟩
    · rw [hRcard, ← card_biUnion_compVerts,
        ← sdiff_compVerts_eq_biUnion G S c_max (s := I) (fun c ↦ by simp [I])]
      exact hcase2 c_max
    · have hsdiff : (Finset.univ : Finset C) \ I = {c_max} := by
        ext c
        simp [I]
      rw [hTcard, hsdiff, Finset.sum_singleton]
      exact hbig
  · have hω4 : 4 ≤ ω := by omega
    let ℓ : ℕ := ω - (compVerts G S c_max).card
    have hℓ_ge1 : 1 ≤ ℓ := by dsimp [ℓ]; omega
    have hℓ_le : ℓ ≤ ω - 3 := by dsimp [ℓ]; omega
    let C' := {c : C // c ≠ c_max}
    have hmap_C' : (Finset.univ : Finset C').map (Function.Embedding.subtype _) =
        Finset.univ.erase c_max := by
      ext c
      simp [C', eq_comm]
    have hcard_C' : Fintype.card C' = ω - 1 := by
      have hc := congrArg Finset.card hmap_C'
      rw [Finset.card_map, Finset.card_univ,
        Finset.card_erase_of_mem (Finset.mem_univ c_max), Finset.card_univ, ← hω_card] at hc
      exact hc
    let n : C' → ℕ := fun i ↦ (compVerts G S i.1).card
    have hn_pos : ∀ i : C', 0 < n i := fun i ↦ card_compVerts_pos G S i.1
    have hsum_n_eq : ∑ i : C', n i = ((Sᶜ : Finset V) \ compVerts G S c_max).card := by
      rw [sdiff_compVerts_eq_biUnion G S c_max
          (s := Finset.univ.erase c_max) (fun c ↦ by simp),
        card_biUnion_compVerts, ← hmap_C', Finset.sum_map]
      rfl
    have hsum_n_ge : ω ≤ ∑ i : C', n i := hsum_n_eq ▸ hcase2 c_max
    by_cases hsmall : ∑ i : C', n i ≤ 2 * ω - 3
    · have hlt_two : ∑ i : C', n i < 2 * Fintype.card C' := by omega
      have hℓ_le_sum : ℓ ≤ ∑ i : C', n i := by omega
      obtain ⟨I₁, hI₁_sum⟩ := exists_subset_sum_eq hn_pos hlt_two hℓ_le_sum
      let I : Finset C := insert c_max (I₁.map (Function.Embedding.subtype _))
      have hc_notMem : c_max ∉ I₁.map (Function.Embedding.subtype _) := by
        simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
        rintro ⟨c, hc_ne, _, rfl⟩
        exact hc_ne rfl
      obtain ⟨hunion, hdisj, hinter, hRcard, _⟩ :=
        compBipartition_props G S (hsdiff_props I).1 (hsdiff_props I).2
      have hR_eq : (I.biUnion (compVerts G S)).card = ω := by
        rw [hRcard, Finset.sum_insert hc_notMem, Finset.sum_map]
        change (compVerts G S c_max).card + ∑ i ∈ I₁, n i = ω
        rw [hI₁_sum]
        dsimp [ℓ]
        omega
      refine ⟨I.biUnion (compVerts G S), (Finset.univ \ I).biUnion (compVerts G S),
        hunion, hdisj, hinter, hR_eq.ge, ?_⟩
      have hpart : (I.biUnion (compVerts G S)).card +
          ((Finset.univ \ I).biUnion (compVerts G S)).card = (Sᶜ : Finset V).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    · have hM_ge : Fintype.card C' ≤ 2 * ω - 3 := by omega
      have hM_le : 2 * ω - 3 ≤ ∑ i : C', n i := by omega
      obtain ⟨n', hn'_pos, hn'_le, hn'_sum⟩ := exists_pos_le_sum_eq hn_pos hM_ge hM_le
      have hn'_lt : ∑ i : C', n' i < 2 * Fintype.card C' := by omega
      have hℓ_le_n' : ℓ ≤ ∑ i : C', n' i := by omega
      obtain ⟨I₁, hI₁_sum⟩ := exists_subset_sum_eq hn'_pos hn'_lt hℓ_le_n'
      let I : Finset C := insert c_max (I₁.map (Function.Embedding.subtype _))
      have hc_notMem : c_max ∉ I₁.map (Function.Embedding.subtype _) := by
        simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
        rintro ⟨c, hc_ne, _, rfl⟩
        exact hc_ne rfl
      obtain ⟨hunion, hdisj, hinter, hRcard, hTcard⟩ :=
        compBipartition_props G S (hsdiff_props I).1 (hsdiff_props I).2
      refine ⟨I.biUnion (compVerts G S), (Finset.univ \ I).biUnion (compVerts G S),
        hunion, hdisj, hinter, ?_, ?_⟩
      · rw [hRcard, Finset.sum_insert hc_notMem, Finset.sum_map]
        have hge : ℓ ≤ ∑ i ∈ I₁, n i := by
          rw [← hI₁_sum]
          exact Finset.sum_le_sum fun i _ ↦ hn'_le i
        change ω ≤ (compVerts G S c_max).card + ∑ i ∈ I₁, n i
        dsimp [ℓ] at hge
        omega
      · have hsdiff_eq :
            Finset.univ \ I = (I₁ᶜ : Finset C').map (Function.Embedding.subtype _) := by
          ext c
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_compl,
            not_or]
          constructor
          · rintro ⟨hc_ne, hnot⟩
            exact ⟨c, hc_ne, fun hmem ↦ hnot ⟨c, hc_ne, hmem, rfl⟩, rfl⟩
          · rintro ⟨_, hc_ne, hnot, rfl⟩
            refine ⟨hc_ne, ?_⟩
            rintro ⟨_, _, hmem, rfl⟩
            exact hnot hmem
        rw [hTcard, hsdiff_eq, Finset.sum_map]
        change ω ≤ ∑ i ∈ I₁ᶜ, n i
        have hge_compl : ∑ i ∈ I₁ᶜ, n' i ≤ ∑ i ∈ I₁ᶜ, n i :=
          Finset.sum_le_sum fun i _ ↦ hn'_le i
        have hadd_n' := Finset.sum_add_sum_compl I₁ n'
        rw [hI₁_sum, hn'_sum] at hadd_n'
        omega

/-- Singleton-free formulation of `exists_component_bipartition_ge_compCount`: if `S` is a
disconnecting cut of `G` with `2 * compCount G S + 1 ≤ (Sᶜ).card` and there is no component `c₀`
whose remaining `compCount G S - 1` components all have cardinality `1`, then `Sᶜ` splits into two
disjoint component unions `R` and `T` with `G.interedges R T = ∅` and
`compCount G S ≤ R.card, T.card`. -/
theorem exists_component_bipartition_ge_compCount_of_not_singleton
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsDisconnectCut G S)
    (hU : 2 * compCount G S + 1 ≤ (Sᶜ : Finset V).card)
    (hno_sing : ¬ ∃ c₀ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
      ∀ c ≠ c₀, (compVerts G S c).card = 1) :
    ∃ R T : Finset V,
      R ∪ T = Sᶜ ∧
      Disjoint R T ∧
      G.interedges R T = ∅ ∧
      compCount G S ≤ R.card ∧
      compCount G S ≤ T.card := by
  refine exists_component_bipartition_ge_compCount hS hU fun c₀ ↦ ?_
  rw [compCount_le_card_sdiff_compVerts_iff]
  by_contra hnot
  push Not at hnot
  refine hno_sing ⟨c₀, fun c hc ↦ ?_⟩
  have hlt := hnot c hc
  have hpos := card_compVerts_pos G S c
  omega

/-! ### 2. Degree Positivity and Normalized Laplacian Toughness Lower Bounds -/

/-- Every nontrivial connected finite simple graph has strictly positive minimum degree. -/
theorem minDegree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    0 < G.minDegree := by
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact False.elim (hwu rfl)
  | @cons _ y _ hadj _ =>
      rw [hu, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset u y).mpr hadj⟩

/-- Every nontrivial connected finite simple graph has strictly positive maximum degree. -/
theorem maxDegree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    0 < G.maxDegree :=
  (minDegree_pos_of_connected hconn).trans_le G.minDegree_le_maxDegree

/-- Every nontrivial connected simple graph is non-edgeless (`G ≠ ⊥`). -/
private lemma ne_bot_of_connected_nontrivial {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ _ _ hadj _ =>
      rintro rfl
      exact hadj

/-- In a connected graph `G`, if `S` is nonempty, every connected component `c` of `G - S` has at
least one edge crossing into `S`. -/
private lemma interedges_compVerts_nonempty_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hSne : S.Nonempty) (c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent) :
    (G.interedges S (compVerts G S c)).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨u₀, hu₀⟩ := compVerts_nonempty G S c
  obtain ⟨p⟩ := hconn u₀ s₀
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ compVerts G S c → b ∈ S →
      ∃ s ∈ S, ∃ u ∈ compVerts G S c, G.Adj s u := by
    intro a b w
    induction w with
    | nil =>
        intro ha hb
        exact False.elim (notMem_of_mem_compVerts ha hb)
    | @cons x y z hxy _ ih =>
        intro hx hz
        by_cases hy : y ∈ S
        · exact ⟨y, hy, x, hx, hxy.symm⟩
        · exact ih (compVerts_eq_of_adj hx hy hxy) hz
  obtain ⟨s, hs, u, hu, hadj⟩ := hwalk p hu₀ hs₀
  exact ⟨(s, u), G.mem_interedges_iff.mpr ⟨hs, hu, hadj⟩⟩

/-- In a connected graph `G`, for every nonempty vertex subset `S`, the number of connected
components of `G - S` never exceeds `G.edgeCutCount S`. -/
theorem compCount_le_edgeCutCount_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hSne : S.Nonempty) :
    compCount G S ≤ G.edgeCutCount S := by
  let C := (G.induce ((S : Set V)ᶜ)).ConnectedComponent
  let _ : Fintype C := Fintype.ofFinite C
  let _ : DecidableEq C := Classical.decEq C
  have hdisj : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint
      (fun c : C ↦ G.interedges S (compVerts G S c)) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    exact Finset.disjoint_left.mp (disjoint_compVerts_of_ne hne)
      (G.mem_interedges_iff.mp hp₁).2.1 (G.mem_interedges_iff.mp hp₂).2.1
  have hsub : Finset.univ.biUnion (fun c : C ↦ G.interedges S (compVerts G S c)) ⊆
      G.interedges S Sᶜ := by
    intro p hp
    obtain ⟨c, _, hp_c⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hs, hu, hadj⟩ := G.mem_interedges_iff.mp hp_c
    exact G.mem_interedges_iff.mpr ⟨hs, compVerts_subset_compl G S c hu, hadj⟩
  rw [compCount_eq_fintype_card, G.edgeCutCount_def]
  calc Fintype.card C
      = ∑ _c : C, 1 := by simp
    _ ≤ ∑ c : C, (G.interedges S (compVerts G S c)).card :=
        Finset.sum_le_sum fun c _ ↦
          (interedges_compVerts_nonempty_of_connected hconn hSne c).card_pos
    _ = (Finset.univ.biUnion fun c : C ↦ G.interedges S (compVerts G S c)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (G.interedges S Sᶜ).card := Finset.card_le_card hsub

/-- Every disconnecting cut `S` of a connected graph `G` satisfies
`compCount G S ≤ S.card * G.maxDegree`. -/
theorem compCount_le_card_mul_maxDegree_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : IsDisconnectCut G S) :
    compCount G S ≤ S.card * G.maxDegree := by
  let _ := Classical.decEq V
  have hSne : S.Nonempty := Finset.card_pos.mp (hS.card_pos_of_connected hconn)
  exact (compCount_le_edgeCutCount_of_connected hconn hSne).trans
    ((G.edgeCutCount_le_vol S).trans (vol_le_card_mul_maxDegree G S))

private lemma coe_le_toughness_of_forall_isDisconnectCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : ℝ}
    (h : ∀ S : Finset V, IsDisconnectCut G S → c ≤ (S.card : ℝ) / (compCount G S : ℝ)) :
    (c : EReal) ≤ G.toughness :=
  coe_le_toughness_iff_forall_isDisconnectCut.mpr h

/-- First cut-ratio lower bound: `(1 : ℝ) / G.maxDegree ≤ S.card / compCount G S` for every
disconnecting cut `S` of a nontrivial connected graph `G`. -/
theorem one_div_maxDegree_le_cut_ratio {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : IsDisconnectCut G S) :
    (1 : ℝ) / (G.maxDegree : ℝ) ≤ (S.card : ℝ) / (compCount G S : ℝ) := by
  have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn)
  have hω_pos : (0 : ℝ) < compCount G S := Nat.cast_pos.mpr hS.compCount_pos
  rw [div_le_div_iff₀ hΔ_pos hω_pos, one_mul]
  exact_mod_cast compCount_le_card_mul_maxDegree_of_connected hconn hS

/-- First `realToughness` lower bound: `1 / Δ(G) ≤ realToughness G` for every nontrivial connected
non-complete graph `G`. -/
theorem one_div_maxDegree_le_realToughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤) :
    (1 : ℝ) / (G.maxDegree : ℝ) ≤ realToughness G :=
  (le_realToughness_iff hG).mpr fun _ hS ↦ one_div_maxDegree_le_cut_ratio hconn hS

/-- First `toughness` lower bound: `((1 / Δ(G) : ℝ) : EReal) ≤ G.toughness` for every nontrivial
connected graph `G`. -/
theorem one_div_maxDegree_le_toughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (((1 : ℝ) / (G.maxDegree : ℝ)) : EReal) ≤ G.toughness :=
  coe_le_toughness_of_forall_isDisconnectCut fun _ hS ↦ one_div_maxDegree_le_cut_ratio hconn hS

/-- Second cut-ratio lower bound: `(Δ(G) + δ(G)) / (Δ(G) * |V|) ≤ S.card / compCount G S` for
every disconnecting cut `S` of a nontrivial connected graph `G`. -/
theorem degree_sum_div_le_cut_ratio {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : IsDisconnectCut G S) :
    ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)) ≤
      (S.card : ℝ) / (compCount G S : ℝ) := by
  have hΔ_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr (maxDegree_pos_of_connected hconn)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hω_pos : (0 : ℝ) < compCount G S := Nat.cast_pos.mpr hS.compCount_pos
  have hS1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr (hS.card_pos_of_connected hconn)
  have hω_indep : (compCount G S : ℝ) ≤ G.indepNum :=
    Nat.cast_le.mpr (compCount_le_indepNum G S)
  have hindep := indepNum_le_card_mul_maxDegree_div (ne_bot_of_connected_nontrivial hconn)
  have hω_le : (compCount G S : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ≤
      (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
    have hden_pos : 0 < (G.maxDegree : ℝ) + (G.minDegree : ℝ) := by positivity
    exact (le_div_iff₀ hden_pos).mp (hω_indep.trans hindep)
  rw [div_le_div_iff₀ (mul_pos hΔ_pos hn_pos) hω_pos]
  calc ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) * (compCount G S : ℝ)
      = (compCount G S : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := mul_comm ..
    _ ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := hω_le
    _ = 1 * ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)) := by ring
    _ ≤ (S.card : ℝ) * ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_right hS1 (by positivity)

/-- Second `realToughness` lower bound: `(Δ(G) + δ(G)) / (Δ(G) * |V|) ≤ realToughness G` for every
nontrivial connected non-complete graph `G`. -/
theorem degree_sum_div_le_realToughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤) :
    ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)) ≤
      realToughness G :=
  (le_realToughness_iff hG).mpr fun _ hS ↦ degree_sum_div_le_cut_ratio hconn hS

/-- Second `toughness` lower bound:
`(((Δ(G) + δ(G)) / (Δ(G) * |V|) : ℝ) : EReal) ≤ G.toughness` for every nontrivial connected
graph `G`. -/
theorem degree_sum_div_le_toughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ((((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
        ((G.maxDegree : ℝ) * (Fintype.card V : ℝ))) : EReal) ≤
      G.toughness :=
  coe_le_toughness_of_forall_isDisconnectCut fun _ hS ↦ degree_sum_div_le_cut_ratio hconn hS

/-- Third cut-ratio lower bound:
`δ(G) * (ξ + 1) / (Δ(G) * ξ) - 2 ≤ S.card / compCount G S` for every disconnecting cut `S` of a
nontrivial connected graph `G`, where `ξ = normLapSpectralShift G`. -/
theorem normLap_shift_bound_le_cut_ratio {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : IsDisconnectCut G S) :
    (G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
        ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2 ≤
      (S.card : ℝ) / (compCount G S : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  let δ : ℝ := (G.minDegree : ℝ)
  let Δ : ℝ := (G.maxDegree : ℝ)
  let ξ : ℝ := normLapSpectralShift G
  let ω : ℝ := (compCount G S : ℝ)
  have hδ_nat : 0 < G.minDegree := minDegree_pos_of_connected hconn
  have hδ_pos : 0 < δ := Nat.cast_pos.mpr hδ_nat
  have hδ_le_Δ : δ ≤ Δ := Nat.cast_le.mpr G.minDegree_le_maxDegree
  have hΔ_pos : 0 < Δ := hδ_pos.trans_le hδ_le_Δ
  have hξ_pos : 0 < ξ := normLapSpectralShift_pos hconn
  have hξ_le1 : ξ ≤ 1 := normLapSpectralShift_le_one G
  have hξ1_pos : 0 < ξ + 1 := by linarith
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hω2_nat : 2 ≤ compCount G S := isDisconnectCut_iff.mp hS
  have hω2 : 2 ≤ ω := Nat.ofNat_le_cast.mpr hω2_nat
  have hω_pos : 0 < ω := by linarith
  have hΔξ_pos : 0 < Δ * ξ := mul_pos hΔ_pos hξ_pos
  have hδξ1_pos : 0 < δ * (ξ + 1) := mul_pos hδ_pos hξ1_pos
  by_cases htriv : δ * (ξ + 1) / (Δ * ξ) ≤ 2
  · have hratio_nn : 0 ≤ (S.card : ℝ) / ω := div_nonneg (Nat.cast_nonneg _) hω_pos.le
    linarith
  · push Not at htriv
    have hB3_pos : 0 < δ * (ξ + 1) / (Δ * ξ) - 2 := sub_pos.mpr htriv
    have hB3_le_one_sub : δ * (ξ + 1) / (Δ * ξ) - 2 ≤ δ * (1 - ξ) / (Δ * ξ) := by
      rw [le_div_iff₀ hΔξ_pos]
      have hmul : (δ * (ξ + 1) / (Δ * ξ) - 2) * (Δ * ξ) = δ * (ξ + 1) - 2 * Δ * ξ := by
        field_simp [hΔξ_pos.ne']
      rw [hmul]
      nlinarith
    have hB3_le_prod : δ * (ξ + 1) / (Δ * ξ) - 2 ≤ δ / (Δ * ξ * (ξ + 1)) := by
      refine hB3_le_one_sub.trans ?_
      rw [div_le_div_iff₀ hΔξ_pos (mul_pos hΔξ_pos hξ1_pos)]
      have hprod : 0 ≤ (δ * Δ * ξ) * ξ ^ 2 := by positivity
      linarith
    have h2m_le : 2 * (G.edgeFinset.card : ℝ) ≤ n * Δ := by
      have h1 : 2 * G.edgeFinset.card = G.vol Finset.univ := G.vol_univ.symm
      have h2 : G.vol Finset.univ ≤ Fintype.card V * G.maxDegree :=
        vol_le_card_mul_maxDegree G Finset.univ
      dsimp [n, Δ]
      exact_mod_cast h1.trans_le h2
    have hω_le : ω ≤ n * Δ * ξ / (δ * (ξ + 1)) := by
      have h1 : ω ≤ (G.indepNum : ℝ) := Nat.cast_le.mpr (compCount_le_indepNum G S)
      have h2 := indepNum_le_two_mul_edges_mul_shift_div hδ_nat
      have h3 : 2 * (G.edgeFinset.card : ℝ) * ξ / (δ * (ξ + 1)) ≤
          n * Δ * ξ / (δ * (ξ + 1)) := by
        refine div_le_div_of_nonneg_right ?_ hδξ1_pos.le
        exact mul_le_mul_of_nonneg_right h2m_le hξ_pos.le
      exact h1.trans (h2.trans h3)
    let _ := Classical.decEq V
    let U : Finset V := Sᶜ
    have hSU_card : (S.card : ℝ) + (U.card : ℝ) = n := by
      dsimp [U, n]
      exact_mod_cast Finset.card_add_card_compl S
    by_cases hU_small : (U.card : ℝ) ≤ 2 * n * Δ * ξ / (δ * (ξ + 1))
    · rw [le_div_iff₀ hω_pos]
      calc (δ * (ξ + 1) / (Δ * ξ) - 2) * ω
          ≤ (δ * (ξ + 1) / (Δ * ξ) - 2) * (n * Δ * ξ / (δ * (ξ + 1))) :=
            mul_le_mul_of_nonneg_left hω_le hB3_pos.le
        _ = n - 2 * n * Δ * ξ / (δ * (ξ + 1)) := by
            field_simp [hΔξ_pos.ne', hδξ1_pos.ne']
        _ ≤ n - (U.card : ℝ) := by linarith
        _ = (S.card : ℝ) := by linarith
    · push Not at hU_small
      have hU_gt_two_ω : 2 * ω < (U.card : ℝ) := by
        calc 2 * ω
            ≤ 2 * (n * Δ * ξ / (δ * (ξ + 1))) := by linarith
          _ = 2 * n * Δ * ξ / (δ * (ξ + 1)) := by ring
          _ < (U.card : ℝ) := hU_small
      have hU_nat : 2 * compCount G S + 1 ≤ U.card := by
        have hlt_nat : 2 * compCount G S < U.card := by
          dsimp [ω] at hU_gt_two_ω
          exact_mod_cast hU_gt_two_ω
        omega
      let volV : ℝ := (G.vol Finset.univ : ℝ)
      let volS : ℝ := (G.vol S : ℝ)
      let volU : ℝ := (G.vol U : ℝ)
      have hvol_part : volS + volU = volV := by
        dsimp [volS, volU, volV, U]
        exact_mod_cast G.vol_add_vol_compl S
      have hvolV_pos : 0 < volV :=
        Nat.cast_pos.mpr (vol_univ_pos_of_ne_bot (ne_bot_of_connected_nontrivial hconn))
      have hvolV_le : volV ≤ n * Δ := by
        have hnat := vol_le_card_mul_maxDegree G Finset.univ
        rw [Finset.card_univ] at hnat
        dsimp [volV, n, Δ]
        exact_mod_cast hnat
      have hvolS_le : volS ≤ (S.card : ℝ) * Δ := by
        dsimp [volS, Δ]
        exact_mod_cast vol_le_card_mul_maxDegree G S
      by_cases hcase2 : ∀ c₀ : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
          compCount G S ≤ (U \ compVerts G S c₀).card
      · obtain ⟨R₀, T₀, hRT₀_union, hRT₀_disj, hRT₀_empty, hR₀_card, hT₀_card⟩ :=
          exists_component_bipartition_ge_compCount hS hU_nat hcase2
        have hsymm_empty : G.interedges T₀ R₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨ht, hr, hadj⟩ := G.mem_interedges_iff.mp hp
          have hmem : (p.2, p.1) ∈ G.interedges R₀ T₀ :=
            G.mem_interedges_iff.mpr ⟨hr, ht, hadj.symm⟩
          rw [hRT₀_empty] at hmem
          exact Finset.notMem_empty _ hmem
        obtain ⟨R, T, hRT_union, hRT_disj, hRT_empty, hR_card, hvol_RT⟩ :
            ∃ R T : Finset V, R ∪ T = U ∧ Disjoint R T ∧ G.interedges R T = ∅ ∧
              compCount G S ≤ R.card ∧ G.vol R ≤ G.vol T := by
          by_cases hle : G.vol R₀ ≤ G.vol T₀
          · exact ⟨R₀, T₀, hRT₀_union, hRT₀_disj, hRT₀_empty, hR₀_card, hle⟩
          · exact ⟨T₀, R₀, Finset.union_comm T₀ R₀ ▸ hRT₀_union, hRT₀_disj.symm,
              hsymm_empty, hT₀_card, by omega⟩
        let volR : ℝ := (G.vol R : ℝ)
        let volT : ℝ := (G.vol T : ℝ)
        have hvol_RT_le : volR ≤ volT := Nat.cast_le.mpr hvol_RT
        have hvol_RT_sum : volR + volT = volU := by
          have hnat : G.vol R + G.vol T = G.vol U := by
            rw [← hRT_union, G.vol_def, G.vol_def, G.vol_def, Finset.sum_union hRT_disj]
          dsimp [volR, volT, volU]
          exact_mod_cast hnat
        have hvolR_nn : 0 ≤ volR := Nat.cast_nonneg _
        have hvolS_nn : 0 ≤ volS := Nat.cast_nonneg _
        have hvolR_le_V : volR ≤ volV := by
          have hvolT_nn : 0 ≤ volT := Nat.cast_nonneg _
          linarith
        have hvolT_le_V : volT ≤ volV := by linarith
        have heq4 : volR * volT ≤ ξ ^ 2 * (volV - volR) * (volV - volT) :=
          vol_mul_vol_le_of_interedges_eq_empty G hRT_empty
        have hsq_R : volR ^ 2 ≤ (ξ * (volV - volR)) ^ 2 := by
          have h1 : volR ^ 2 ≤ volR * volT := by nlinarith
          have h2 : ξ ^ 2 * (volV - volR) * (volV - volT) ≤ (ξ * (volV - volR)) ^ 2 := by
            have hdiff : volV - volT ≤ volV - volR := by linarith
            have hnn : 0 ≤ ξ ^ 2 * (volV - volR) := by
              have : 0 ≤ volV - volR := by linarith
              positivity
            calc ξ ^ 2 * (volV - volR) * (volV - volT)
                ≤ ξ ^ 2 * (volV - volR) * (volV - volR) :=
                  mul_le_mul_of_nonneg_left hdiff hnn
              _ = (ξ * (volV - volR)) ^ 2 := by ring
          exact h1.trans (heq4.trans h2)
        have hlin_R : volR ≤ ξ * (volV - volR) := by
          have hrhs_nn : 0 ≤ ξ * (volV - volR) :=
            mul_nonneg hξ_pos.le (sub_nonneg.mpr hvolR_le_V)
          nlinarith
        have heq5 : (1 - ξ ^ 2) * volR ≤ ξ * (1 - ξ) * volV := by
          have hstep : (1 + ξ) * volR ≤ ξ * volV := by linarith
          have h1ξ_nn : 0 ≤ 1 - ξ := by linarith
          calc (1 - ξ ^ 2) * volR
              = (1 - ξ) * ((1 + ξ) * volR) := by ring
            _ ≤ (1 - ξ) * (ξ * volV) := mul_le_mul_of_nonneg_left hstep h1ξ_nn
            _ = ξ * (1 - ξ) * volV := by ring
        have heq6 : volR * volV ≤ (ξ ^ 2 * volV + (1 - ξ ^ 2) * volR) * (volS + volR) := by
          have hT_sub : volT = volV - volS - volR := by linarith
          have hVT_sub : volV - volT = volS + volR := by linarith
          have hlhs_id : volR * volT = volR * volV - volR * (volS + volR) := by
            rw [hT_sub]; ring
          have hrhs_id : ξ ^ 2 * (volV - volR) * (volV - volT) =
              (ξ ^ 2 * volV + (1 - ξ ^ 2) * volR) * (volS + volR) -
                volR * (volS + volR) := by
            rw [hVT_sub]; ring
          linarith
        have hmul_V : volR * volV ≤ ξ * volV * (volS + volR) := by
          have hcoef : ξ ^ 2 * volV + (1 - ξ ^ 2) * volR ≤ ξ * volV := by linarith
          exact heq6.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))
        have hcancel_V : (1 - ξ) * volR ≤ ξ * volS := by
          have hdiv : volR ≤ ξ * (volS + volR) := by
            have h' : volV * volR ≤ volV * (ξ * (volS + volR)) := by linarith
            exact le_of_mul_le_mul_left h' hvolV_pos
          linarith
        have hvolR_ge : ω * δ ≤ volR := by
          have h1 : ω ≤ (R.card : ℝ) := Nat.cast_le.mpr hR_card
          have h2 : (R.card : ℝ) * δ ≤ volR := by
            dsimp [δ, volR]
            exact_mod_cast card_mul_minDegree_le_vol G R
          exact (mul_le_mul_of_nonneg_right h1 hδ_pos.le).trans h2
        have hkey : δ * (1 - ξ) * ω ≤ Δ * ξ * (S.card : ℝ) := by
          have h1ξ_nn : 0 ≤ 1 - ξ := by linarith
          calc δ * (1 - ξ) * ω
              = (1 - ξ) * (ω * δ) := by ring
            _ ≤ (1 - ξ) * volR := mul_le_mul_of_nonneg_left hvolR_ge h1ξ_nn
            _ ≤ ξ * volS := hcancel_V
            _ ≤ ξ * ((S.card : ℝ) * Δ) := mul_le_mul_of_nonneg_left hvolS_le hξ_pos.le
            _ = Δ * ξ * (S.card : ℝ) := by ring
        have hratio_ge : δ * (1 - ξ) / (Δ * ξ) ≤ (S.card : ℝ) / ω := by
          rw [div_le_div_iff₀ hΔξ_pos hω_pos]
          linarith [hkey]
        exact hB3_le_one_sub.trans hratio_ge
      · push Not at hcase2
        obtain ⟨c₀, hc₀_lt⟩ := hcase2
        let C := (G.induce ((S : Set V)ᶜ)).ConnectedComponent
        let _ : Fintype C := Fintype.ofFinite C
        let _ : DecidableEq C := Classical.decEq C
        let W : Finset V := U \ compVerts G S c₀
        have hW_eq : W = (Finset.univ.erase c₀).biUnion (compVerts G S) :=
          sdiff_compVerts_eq_biUnion G S c₀ (s := Finset.univ.erase c₀) (fun c ↦ by simp)
        have herase_card : (Finset.univ.erase c₀).card = compCount G S - 1 := by
          have h1 : (Finset.univ.erase c₀).card + 1 = Fintype.card C := by
            simpa using Finset.card_erase_add_one (Finset.mem_univ c₀)
          have h2 : compCount G S = Fintype.card C := compCount_eq_fintype_card G S
          omega
        have hW_ge : compCount G S - 1 ≤ W.card := by
          rw [hW_eq, card_biUnion_compVerts, ← herase_card]
          calc (Finset.univ.erase c₀).card
              = ∑ _c ∈ Finset.univ.erase c₀, 1 := by simp
            _ ≤ ∑ c ∈ Finset.univ.erase c₀, (compVerts G S c).card :=
                Finset.sum_le_sum fun c _ ↦ card_compVerts_pos G S c
        have hW_lt : W.card < compCount G S := hc₀_lt
        have hW_card_nat : W.card = compCount G S - 1 := by omega
        have hall_one : ∀ c ∈ Finset.univ.erase c₀, (compVerts G S c).card = 1 := by
          by_contra hnot1
          push Not at hnot1
          obtain ⟨c₁, hc₁_mem, hc₁_ne1⟩ := hnot1
          have hc₁_pos := card_compVerts_pos G S c₁
          have hc₁_ge2 : 2 ≤ (compVerts G S c₁).card := by omega
          have hge_ω : compCount G S ≤ W.card :=
            (compCount_le_card_sdiff_compVerts_iff c₀).mpr
              ⟨c₁, Finset.ne_of_mem_erase hc₁_mem, hc₁_ge2⟩
          omega
        have hWU_empty : G.interedges W U = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpW, hpU, hadj⟩ := G.mem_interedges_iff.mp hp
          rw [hW_eq] at hpW
          obtain ⟨c, hc_mem, hp_c⟩ := Finset.mem_biUnion.mp hpW
          have hmem : p ∈ G.interedges (compVerts G S c) Sᶜ :=
            G.mem_interedges_iff.mpr ⟨hp_c, hpU, hadj⟩
          rw [interedges_compVerts_compl_eq_empty_of_card_eq_one G S (hall_one c hc_mem)] at hmem
          exact Finset.notMem_empty _ hmem
        let volW : ℝ := (G.vol W : ℝ)
        have hmix_W : volW * volU ≤ ξ ^ 2 * (volV - volW) * (volV - volU) :=
          vol_mul_vol_le_of_interedges_eq_empty G hWU_empty
        have heq3 : volW * volU ≤ ξ ^ 2 * volV * volS := by
          have hVW_le : volV - volW ≤ volV := by
            have : 0 ≤ volW := Nat.cast_nonneg _
            linarith
          have hVU_eq : volV - volU = volS := by linarith
          rw [hVU_eq] at hmix_W
          have hvolS_nn : 0 ≤ volS := Nat.cast_nonneg _
          refine hmix_W.trans ?_
          calc ξ ^ 2 * (volV - volW) * volS
              = ξ ^ 2 * volS * (volV - volW) := by ring
            _ ≤ ξ ^ 2 * volS * volV := mul_le_mul_of_nonneg_left hVW_le (by positivity)
            _ = ξ ^ 2 * volV * volS := by ring
        have hW_card_real : (W.card : ℝ) = ω - 1 := by
          rw [hW_card_nat, Nat.cast_sub (by omega : 1 ≤ compCount G S), Nat.cast_one]
        have hW_ge_half : ω / 2 ≤ (W.card : ℝ) := by linarith
        have hWU_prod : ω * n * Δ * ξ / (δ * (ξ + 1)) ≤ (W.card : ℝ) * (U.card : ℝ) := by
          have h1 : ω / 2 * (2 * n * Δ * ξ / (δ * (ξ + 1))) ≤ (W.card : ℝ) * (U.card : ℝ) :=
            mul_le_mul hW_ge_half hU_small.le (by positivity) (Nat.cast_nonneg _)
          have h2 : ω / 2 * (2 * n * Δ * ξ / (δ * (ξ + 1))) =
              ω * n * Δ * ξ / (δ * (ξ + 1)) := by ring
          rwa [h2] at h1
        have hvolW_ge : (W.card : ℝ) * δ ≤ volW := by
          dsimp [δ, volW]
          exact_mod_cast card_mul_minDegree_le_vol G W
        have hvolU_ge : (U.card : ℝ) * δ ≤ volU := by
          dsimp [δ, volU]
          exact_mod_cast card_mul_minDegree_le_vol G U
        have hlhs_chain : δ * ω * n * Δ * ξ / (ξ + 1) ≤ volW * volU := by
          calc δ * ω * n * Δ * ξ / (ξ + 1)
              = δ ^ 2 * (ω * n * Δ * ξ / (δ * (ξ + 1))) := by
                field_simp [hδ_pos.ne', hξ1_pos.ne']
            _ ≤ δ ^ 2 * ((W.card : ℝ) * (U.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hWU_prod (by positivity)
            _ = ((W.card : ℝ) * δ) * ((U.card : ℝ) * δ) := by ring
            _ ≤ volW * volU :=
                mul_le_mul hvolW_ge hvolU_ge (by positivity) (Nat.cast_nonneg _)
        have hrhs_chain : ξ ^ 2 * volV * volS ≤ n * Δ ^ 2 * ξ ^ 2 * (S.card : ℝ) := by
          calc ξ ^ 2 * volV * volS
              = ξ ^ 2 * (volV * volS) := by ring
            _ ≤ ξ ^ 2 * ((n * Δ) * ((S.card : ℝ) * Δ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hvolV_le hvolS_le (Nat.cast_nonneg _) (by positivity))
                  (sq_nonneg ξ)
            _ = n * Δ ^ 2 * ξ ^ 2 * (S.card : ℝ) := by ring
        have hcombined : δ * ω * n * Δ * ξ / (ξ + 1) ≤ n * Δ ^ 2 * ξ ^ 2 * (S.card : ℝ) :=
          hlhs_chain.trans (heq3.trans hrhs_chain)
        have hratio_ge : δ / (Δ * ξ * (ξ + 1)) ≤ (S.card : ℝ) / ω := by
          rw [div_le_div_iff₀ (mul_pos hΔξ_pos hξ1_pos) hω_pos]
          have hclear : (n * Δ * ξ) * (δ * ω) ≤
              (n * Δ * ξ) * ((S.card : ℝ) * (Δ * ξ * (ξ + 1))) := by
            have hmul := mul_le_mul_of_nonneg_right hcombined hξ1_pos.le
            have hcancel : δ * ω * n * Δ * ξ / (ξ + 1) * (ξ + 1) =
                (n * Δ * ξ) * (δ * ω) := by
              field_simp [hξ1_pos.ne']
            rw [hcancel] at hmul
            calc (n * Δ * ξ) * (δ * ω)
                ≤ n * Δ ^ 2 * ξ ^ 2 * (S.card : ℝ) * (ξ + 1) := hmul
              _ = (n * Δ * ξ) * ((S.card : ℝ) * (Δ * ξ * (ξ + 1))) := by ring
          exact le_of_mul_le_mul_left hclear (by positivity)
        exact hB3_le_prod.trans hratio_ge

/-- Third `realToughness` lower bound:
`δ(G) * (ξ + 1) / (Δ(G) * ξ) - 2 ≤ realToughness G` for every nontrivial connected non-complete
graph `G`. -/
theorem normLap_shift_bound_le_realToughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤) :
    (G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
        ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2 ≤
      realToughness G :=
  (le_realToughness_iff hG).mpr fun _ hS ↦ normLap_shift_bound_le_cut_ratio hconn hS

/-- Third `toughness` lower bound:
`((δ(G) * (ξ + 1) / (Δ(G) * ξ) - 2 : ℝ) : EReal) ≤ G.toughness` for every nontrivial connected
graph `G`. -/
theorem normLap_shift_bound_le_toughness {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (((G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
        ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2) : EReal) ≤
      G.toughness :=
  coe_le_toughness_of_forall_isDisconnectCut fun _ hS ↦ normLap_shift_bound_le_cut_ratio hconn hS

/-- **Normalized Laplacian lower bound on `realToughness`**: for every nontrivial connected
non-complete finite simple graph `G`, `realToughness G` is bounded below by the maximum of
`1 / Δ(G)`, `(Δ(G) + δ(G)) / (Δ(G) * |V|)`, and `δ(G) * (ξ + 1) / (Δ(G) * ξ) - 2`. -/
theorem realToughness_ge_max_degree_normLap_bounds
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    max ((1 : ℝ) / (G.maxDegree : ℝ))
        (max (((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)))
          ((G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
            ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2)) ≤
      realToughness G :=
  max_le (one_div_maxDegree_le_realToughness hconn hG)
    (max_le (degree_sum_div_le_realToughness hconn hG)
      (normLap_shift_bound_le_realToughness hconn hG))

/-- **Normalized Laplacian lower bound on graph toughness**: for every nontrivial connected finite
simple graph `G`,
$$\tau_G \ge \max\left\{\frac{1}{\Delta_G},\; \frac{\Delta_G + \delta_G}{\Delta_G n},\;
  \frac{\delta_G (\xi + 1)}{\Delta_G \xi} - 2\right\},$$
where $\xi = \max\{|1 - \xi_1^G|, |1 - \xi_{n-1}^G|\}$. -/
theorem toughness_ge_max_degree_normLap_bounds
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ((max ((1 : ℝ) / (G.maxDegree : ℝ))
        (max (((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
            ((G.maxDegree : ℝ) * (Fintype.card V : ℝ)))
          ((G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
            ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2))) : EReal) ≤
      G.toughness := by
  by_cases hG : G = ⊤
  · subst hG
    rw [toughness_top]
    exact le_top
  · rw [toughness_eq_coe_realToughness hG]
    exact EReal.coe_le_coe_iff.mpr (realToughness_ge_max_degree_normLap_bounds hconn hG)

/-! ### 3. Brouwer's Toughness Bound for Regular Graphs -/

/-- The second-largest absolute adjacency eigenvalue
$\lambda = \max\{|\lambda_2^G|, |\lambda_n^G|\}$ of a finite simple graph `G` on a nontrivial
vertex type `V`. -/
noncomputable def adjSpectralSecondMax {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  max
    |(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩|
    |(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩|

/-- Definitional expansion of `adjSpectralSecondMax`. -/
theorem adjSpectralSecondMax_def {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjSpectralSecondMax G =
      max
        |(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩|
        |(G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩| := by
  unfold adjSpectralSecondMax
  congr!

/-- `adjSpectralSecondMax G` is always nonnegative. -/
theorem adjSpectralSecondMax_nonneg {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    0 ≤ adjSpectralSecondMax G := by
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  rw [adjSpectralSecondMax_def]
  exact (abs_nonneg _).trans (le_max_left _ _)

/-- Every nontrivial connected `d`-regular graph has `0 < d`. -/
theorem degree_pos_of_connected_of_isRegularOfDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    0 < d := by
  obtain ⟨u, _⟩ := exists_pair_ne V
  rw [← hreg.degree_eq u]
  exact (minDegree_pos_of_connected hconn).trans_le (G.minDegree_le_degree u)

private lemma minDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.minDegree = d := by
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  exact hu.trans (hreg.degree_eq u)

private lemma maxDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.maxDegree = d := by
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  exact hu.trans (hreg.degree_eq u)

/-- On any `d`-regular graph with `0 < d` on `[Nontrivial V]`, the normalized Laplacian spectral
shift equals `adjSpectralSecondMax G / d`. -/
theorem normLapSpectralShift_eq_of_isRegularOfDegree_of_pos {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    normLapSpectralShift G = adjSpectralSecondMax G / (d : ℝ) := by
  let _ := Classical.decEq V
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : 1 - G.maxNormLapEigenvalue =
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ / (d : ℝ) := by
    rw [one_sub_maxNormLapEigenvalue_eq_normAdjEigenvalue_last G,
      G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd,
      G.eigenvalues₀_normAdjMatrix_eq hd_real]
  have h2 : 1 - G.normLapSecondEigenvalue =
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨1, Fintype.one_lt_card⟩ / (d : ℝ) := by
    rw [one_sub_normLapSecondEigenvalue_eq_normAdjEigenvalue_one G Fintype.one_lt_card,
      G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd,
      G.eigenvalues₀_normAdjMatrix_eq hd_real]
  rw [normLapSpectralShift_def, adjSpectralSecondMax_def, h1, h2,
    abs_div, abs_div, abs_of_pos hd_real, max_comm, max_div_div_right hd_real.le]

/-- On any nontrivial connected `d`-regular graph `G`,
`normLapSpectralShift G = adjSpectralSecondMax G / d`. -/
theorem normLapSpectralShift_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    normLapSpectralShift G = adjSpectralSecondMax G / (d : ℝ) :=
  normLapSpectralShift_eq_of_isRegularOfDegree_of_pos hreg
    (degree_pos_of_connected_of_isRegularOfDegree hconn hreg)

/-- Every nontrivial connected `d`-regular graph has `0 < adjSpectralSecondMax G`. -/
theorem adjSpectralSecondMax_pos {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    0 < adjSpectralSecondMax G := by
  have hd : 0 < (d : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_connected_of_isRegularOfDegree hconn hreg)
  have hξ : 0 < normLapSpectralShift G := normLapSpectralShift_pos hconn
  rw [normLapSpectralShift_eq_of_isRegularOfDegree hconn hreg] at hξ
  exact (div_pos_iff_of_pos_right hd).mp hξ

/-- **Brouwer's toughness lower bound (`realToughness` form)**: every nontrivial connected
non-complete `d`-regular graph `G` satisfies
`(d : ℝ) / adjSpectralSecondMax G - 1 ≤ realToughness G`. -/
theorem realToughness_ge_brouwer_bound_of_isRegularOfDegree
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (hG : G ≠ ⊤) :
    (d : ℝ) / adjSpectralSecondMax G - 1 ≤ realToughness G := by
  have hd : 0 < (d : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_connected_of_isRegularOfDegree hconn hreg)
  have hlam : 0 < adjSpectralSecondMax G := adjSpectralSecondMax_pos hconn hreg
  have hbound := normLap_shift_bound_le_realToughness hconn hG
  rw [minDegree_eq_of_isRegularOfDegree hreg, maxDegree_eq_of_isRegularOfDegree hreg,
    normLapSpectralShift_eq_of_isRegularOfDegree hconn hreg] at hbound
  have halg : (d : ℝ) * (adjSpectralSecondMax G / (d : ℝ) + 1) /
      ((d : ℝ) * (adjSpectralSecondMax G / (d : ℝ))) - 2 =
      (d : ℝ) / adjSpectralSecondMax G - 1 := by
    field_simp [hd.ne', hlam.ne']
    ring
  rwa [halg] at hbound

/-- **Brouwer's toughness lower bound**: every nontrivial connected `d`-regular graph `G` satisfies
`(((d : ℝ) / adjSpectralSecondMax G - 1) : EReal) ≤ G.toughness`. -/
theorem toughness_ge_brouwer_bound_of_isRegularOfDegree
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    (((d : ℝ) / adjSpectralSecondMax G - 1) : EReal) ≤ G.toughness := by
  by_cases hG : G = ⊤
  · subst hG
    rw [toughness_top]
    exact le_top
  · rw [toughness_eq_coe_realToughness hG]
    exact EReal.coe_le_coe_iff.mpr
      (realToughness_ge_brouwer_bound_of_isRegularOfDegree hconn hreg hG)

/-! ### 4. Concrete Intended-Domain Witness (`cycleGraph 4`) -/

private lemma not_isDisconnectCut_cycleGraph_four_of_card_eq_one
    {S : Finset (Fin 4)} (hS1 : S.card = 1) :
    ¬ IsDisconnectCut (cycleGraph 4) S := by
  let G := cycleGraph 4
  have hcard : S.card + 2 ≤ Fintype.card (Fin 4) := by simp [hS1]
  rw [isDisconnectCut_iff_not_connected_induce_compl hcard, not_not]
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS1
  have h1 : s + 1 ∈ ((({s} : Finset (Fin 4)) : Set (Fin 4))ᶜ) := by
    fin_cases s <;> decide
  have h2 : s + 2 ∈ ((({s} : Finset (Fin 4)) : Set (Fin 4))ᶜ) := by
    fin_cases s <;> decide
  have h3 : s + 3 ∈ ((({s} : Finset (Fin 4)) : Set (Fin 4))ᶜ) := by
    fin_cases s <;> decide
  let H := G.induce ((({s} : Finset (Fin 4)) : Set (Fin 4))ᶜ)
  have hr12 : H.Reachable ⟨s + 1, h1⟩ ⟨s + 2, h2⟩ :=
    Adj.reachable (show G.Adj (s + 1) (s + 2) by fin_cases s <;> decide)
  have hr23 : H.Reachable ⟨s + 2, h2⟩ ⟨s + 3, h3⟩ :=
    Adj.reachable (show G.Adj (s + 2) (s + 3) by fin_cases s <;> decide)
  have hmem3 : ∀ z : ↑((({s} : Finset (Fin 4)) : Set (Fin 4))ᶜ),
      z = ⟨s + 1, h1⟩ ∨ z = ⟨s + 2, h2⟩ ∨ z = ⟨s + 3, h3⟩ := by
    rintro ⟨z, hz⟩
    have hne : z ≠ s := by simpa using hz
    simp only [Subtype.mk.injEq]
    fin_cases s <;> fin_cases z <;> first | exact False.elim (hne rfl) | decide
  refine { nonempty := ⟨⟨s + 1, h1⟩⟩, preconnected := fun x y ↦ ?_ }
  rcases hmem3 x with rfl | rfl | rfl <;> rcases hmem3 y with rfl | rfl | rfl
  · exact Reachable.refl _
  · exact hr12
  · exact hr12.trans hr23
  · exact hr12.symm
  · exact Reachable.refl _
  · exact hr23
  · exact (hr12.trans hr23).symm
  · exact hr23.symm
  · exact Reachable.refl _

/-- **Concrete intended-domain witness on $C_4$ (`cycleGraph 4`)**: `cycleGraph 4` is a connected,
non-complete, `2`-regular graph on `4` vertices with `normLapSpectralShift = 1`,
`adjSpectralSecondMax = 2`, exact toughness `realToughness = 1` (`G.toughness = 1`), and explicit
lower bound `((1 / 2 : ℝ) : EReal) ≤ (cycleGraph 4).toughness` from
`toughness_ge_max_degree_normLap_bounds`. -/
theorem cycleGraph_four_toughness_witness :
    let G := cycleGraph 4
    G.Connected ∧
      G ≠ ⊤ ∧
      G.IsRegularOfDegree 2 ∧
      normLapSpectralShift G = 1 ∧
      adjSpectralSecondMax G = 2 ∧
      max ((1 : ℝ) / (G.maxDegree : ℝ))
          (max (((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
              ((G.maxDegree : ℝ) * (Fintype.card (Fin 4) : ℝ)))
            ((G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
              ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2)) = 1 / 2 ∧
      ((1 / 2 : ℝ) : EReal) ≤ G.toughness ∧
      realToughness G = 1 ∧
      G.toughness = 1 := by
  intro G
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hadj : G.Adj 0 2 := by
      rw [htop]
      decide
    exact absurd hadj (by decide)
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1)
  have hmin : G.minDegree = 2 := minDegree_eq_of_isRegularOfDegree hreg
  have hmax : G.maxDegree = 2 := maxDegree_eq_of_isRegularOfDegree hreg
  have hmu1 : G.normAdjEigenvalue ⟨1, by simp⟩ = 0 := by
    rw [G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg (by norm_num) ⟨1, by simp⟩,
      eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hmu3 : G.normAdjEigenvalue ⟨3, by simp⟩ = -1 := by
    rw [G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg (by norm_num) ⟨3, by simp⟩,
      eigenvalues₀_normAdjMatrix_cycleGraph_four]
    rfl
  have hshift : normLapSpectralShift G = 1 := by
    rw [normLapSpectralShift_def,
      one_sub_maxNormLapEigenvalue_eq_normAdjEigenvalue_last G,
      one_sub_normLapSecondEigenvalue_eq_normAdjEigenvalue_one G (by simp)]
    change max |G.normAdjEigenvalue ⟨3, by simp⟩| |G.normAdjEigenvalue ⟨1, by simp⟩| = 1
    rw [hmu3, hmu1]
    norm_num
  have hadj2 : adjSpectralSecondMax G = 2 := by
    have hrel := normLapSpectralShift_eq_of_isRegularOfDegree hconn hreg
    rw [hshift] at hrel
    linarith
  have hbound_val :
      max ((1 : ℝ) / (G.maxDegree : ℝ))
          (max (((G.maxDegree : ℝ) + (G.minDegree : ℝ)) /
              ((G.maxDegree : ℝ) * (Fintype.card (Fin 4) : ℝ)))
            ((G.minDegree : ℝ) * (normLapSpectralShift G + 1) /
              ((G.maxDegree : ℝ) * normLapSpectralShift G) - 2)) = 1 / 2 := by
    rw [hmin, hmax, hshift, Fintype.card_fin]
    norm_num
  have hlb_ereal : ((1 / 2 : ℝ) : EReal) ≤ G.toughness := by
    have hrt_lb := realToughness_ge_max_degree_normLap_bounds hconn hne_top
    rw [hbound_val] at hrt_lb
    rw [toughness_eq_coe_realToughness hne_top]
    exact EReal.coe_le_coe_iff.mpr hrt_lb
  have hrt_ge1 : 1 ≤ realToughness G := by
    refine (le_realToughness_iff hne_top).mpr fun S hS ↦ ?_
    have hS_pos : 0 < S.card := hS.card_pos_of_connected hconn
    have hS_le2 : S.card ≤ 2 := by
      have h := hS.card_add_two_le
      rw [Fintype.card_fin] at h
      omega
    have hS_ne1 : S.card ≠ 1 := fun h1 ↦ not_isDisconnectCut_cycleGraph_four_of_card_eq_one h1 hS
    have hS_eq2 : S.card = 2 := by omega
    have hω_le2 : compCount G S ≤ 2 := by
      let _ : Fintype (G.induce ((S : Set (Fin 4))ᶜ)).ConnectedComponent := Fintype.ofFinite _
      have h1 : compCount G S ≤ (Sᶜ : Finset (Fin 4)).card := by
        rw [compCount_eq_fintype_card, ← sum_card_compVerts_eq_card_compl G S]
        calc Fintype.card (G.induce ((S : Set (Fin 4))ᶜ)).ConnectedComponent
            = ∑ _c : (G.induce ((S : Set (Fin 4))ᶜ)).ConnectedComponent, 1 := by simp
          _ ≤ ∑ c, (compVerts G S c).card :=
              Finset.sum_le_sum fun c _ ↦ card_compVerts_pos G S c
      rw [Finset.card_compl, Fintype.card_fin, hS_eq2] at h1
      exact h1
    have hω_eq2 : compCount G S = 2 := le_antisymm hω_le2 (isDisconnectCut_iff.mp hS)
    rw [hS_eq2, hω_eq2]
    norm_num
  have hrt_le1 : realToughness G ≤ 1 := by
    let S₀ : Finset (Fin 4) := {0, 2}
    have hS₀_card : S₀.card + 2 ≤ Fintype.card (Fin 4) := by decide
    have hS₀_disc : IsDisconnectCut G S₀ := by
      rw [isDisconnectCut_iff_not_connected_induce_compl hS₀_card]
      intro hconn₀
      have h1 : (1 : Fin 4) ∈ ((S₀ : Set (Fin 4))ᶜ) := by decide
      have h3 : (3 : Fin 4) ∈ ((S₀ : Set (Fin 4))ᶜ) := by decide
      obtain ⟨p⟩ := hconn₀ ⟨1, h1⟩ ⟨3, h3⟩
      cases p with
      | @cons _ y _ hadj _ =>
          rcases y with ⟨y, hy⟩
          fin_cases y
          · exact hy (by decide)
          · exact absurd hadj (by decide : ¬ G.Adj 1 1)
          · exact hy (by decide)
          · exact absurd hadj (by decide : ¬ G.Adj 1 3)
    have hω_le2 : compCount G S₀ ≤ 2 := by
      let _ : Fintype (G.induce ((S₀ : Set (Fin 4))ᶜ)).ConnectedComponent := Fintype.ofFinite _
      have h1 : compCount G S₀ ≤ (S₀ᶜ : Finset (Fin 4)).card := by
        rw [compCount_eq_fintype_card, ← sum_card_compVerts_eq_card_compl G S₀]
        calc Fintype.card (G.induce ((S₀ : Set (Fin 4))ᶜ)).ConnectedComponent
            = ∑ _c : (G.induce ((S₀ : Set (Fin 4))ᶜ)).ConnectedComponent, 1 := by simp
          _ ≤ ∑ c, (compVerts G S₀ c).card :=
              Finset.sum_le_sum fun c _ ↦ card_compVerts_pos G S₀ c
      have hcompl : (S₀ᶜ : Finset (Fin 4)).card = 2 := by decide
      omega
    have hω_eq2 : compCount G S₀ = 2 := le_antisymm hω_le2 (isDisconnectCut_iff.mp hS₀_disc)
    have hle := realToughness_le_of_isDisconnectCut hS₀_disc
    have hc : S₀.card = 2 := by decide
    rw [hc, hω_eq2] at hle
    norm_num at hle
    exact hle
  have hrt : realToughness G = 1 := le_antisymm hrt_le1 hrt_ge1
  have ht : G.toughness = 1 := by
    rw [toughness_eq_coe_realToughness hne_top, hrt]
    rfl
  exact ⟨hconn, hne_top, hreg, hshift, hadj2, hbound_val, hlb_ereal, hrt, ht⟩

end Papers.arxiv_2301_02981
