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

public import PaperLib.Combinatorics.SpectralGraph.TriangleCounting
public import Papers.arxiv_2304_00716.Case1Analysis
public import Papers.arxiv_2304_00716.CaseAnalysis
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ExtremalBounds
public import Papers.arxiv_2304_00716.LocalStructure
import Papers.arxiv_2304_00716.ExtremalPoly

/-!
# Main Theorem: Complete Solution of Zhai–Shu's Question for Even Size $m \ge 258$

This module assembles the Case 2 elimination (`case2_impossible`), Case 1 classification
(`case1_classification`), Claim 4.1 (`claim_4_1_oddGirth_eq_five`), and extremal existence
(`exists_isSpectralExtremal`) to establish Theorem 1.7 (`\label{thm-main}`) of
`arXiv:2304.00716v2`, also recalling Conjecture 1.2 (`\label{conj-BN}`, Bollobás–Nikiforov) and
verifying unconditional non-degenerate joint-hypothesis witnesses across all three residue classes
`m % 3 ∈ {0, 1, 2}` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.00716».conj_bollobas_nikiforov`: recall of the Bollobás–Nikiforov
  conjecture (`\label{conj-BN}`).
* `Papers.«arxiv-2304.00716».isSpectralExtremal_unique_structure`: every spectral extremal graph of
  even size `m ≥ 258` has non-isolated core isomorphic to $Y_m$, $T_m$, or $L_m$ according to
  `m % 3`.
* `Papers.«arxiv-2304.00716».thm_main` and `Papers.«arxiv-2304.00716».thm_main_of_degree_pos`:
  Theorem 1.7 (`\label{thm-main}`) up to isolated vertices and for isolated-vertex-free graphs.
* `Papers.«arxiv-2304.00716».isSpectralExtremal_graphYm`,
  `Papers.«arxiv-2304.00716».isSpectralExtremal_graphTm`,
  `Papers.«arxiv-2304.00716».isSpectralExtremal_graphLm`,
  `Papers.«arxiv-2304.00716».witness_thm_main_mod0`,
  `Papers.«arxiv-2304.00716».witness_thm_main_mod1`,
  `Papers.«arxiv-2304.00716».witness_thm_main_mod2`: extremality of $Y_m, T_m, L_m$ and
  unconditional non-degenerate witnesses at `m = 258, 260, 262`.

## Source correspondence

* `\label{conj-BN}` (`2023-A-solution-of-Zhai-Shu_s-question.tex`, lines 291–298):
  `conj_bollobas_nikiforov`, `conj_bollobas_nikiforov_def`, `conj_bollobas_nikiforov_iff`,
  `conj_bollobas_nikiforov_iff_forall_fintype`.
* Theorem 1.7 (`\label{thm-main}`, `2023-A-solution-of-Zhai-Shu_s-question.tex`, lines 436–449
  and 1032–1363): `isSpectralExtremal_unique_structure`, `thm_main`, `thm_main_of_degree_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

/-! ### 1. Bollobás–Nikiforov Conjecture (Conjecture 1.2) -/

/-- **Bollobás–Nikiforov Conjecture (2007)**: every $K_{r+1}$-free finite simple graph of order
`n ≥ r + 1` and size `m` satisfies `λ₁(G)² + λ₂(G)² ≤ 2(1 - 1/r)m`. -/
def conj_bollobas_nikiforov : Prop :=
  SimpleGraph.BollobasNikiforovCliqueFreeConjecture

theorem conj_bollobas_nikiforov_def :
    conj_bollobas_nikiforov = SimpleGraph.BollobasNikiforovCliqueFreeConjecture := by
  rfl

theorem conj_bollobas_nikiforov_iff :
    conj_bollobas_nikiforov ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ)
        (hr : 1 ≤ r) (hn : r + 1 ≤ n), G.CliqueFree (r + 1) →
        G.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ ^ 2 +
          G.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ ^ 2 ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rw [conj_bollobas_nikiforov_def]
  exact SimpleGraph.bollobasNikiforovCliqueFreeConjecture_iff

theorem conj_bollobas_nikiforov_iff_forall_fintype.{u} :
    conj_bollobas_nikiforov ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (r : ℕ) (hr : 1 ≤ r) (hn : r + 1 ≤ Fintype.card V), G.CliqueFree (r + 1) →
        G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
          2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rw [conj_bollobas_nikiforov_def]
  exact SimpleGraph.bollobasNikiforovCliqueFreeConjecture_iff_forall_fintype

/-! ### 2. Structural Uniqueness and Main Theorem -/

/-- When every vertex of `G` has positive degree, `nonIsolatedInduce G` is canonically isomorphic
to `G`. -/
def nonIsolatedInduceIsoSelf {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) : nonIsolatedInduce G ≃g G where
  toFun := Subtype.val
  invFun v := ⟨v, (mem_nonIsolatedSet G v).mpr (hdeg v)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem nonIsolatedInduceIsoSelf_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (x : nonIsolatedSet G) :
    nonIsolatedInduceIsoSelf hdeg x = x.1 := by
  rfl

@[simp]
theorem nonIsolatedInduceIsoSelf_symm_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    (nonIsolatedInduceIsoSelf hdeg).symm v = ⟨v, (mem_nonIsolatedSet G v).mpr (hdeg v)⟩ := by
  rfl

/-- Every spectral extremal triangle-free non-bipartite graph `G` of even size `m ≥ 258` has
non-isolated core isomorphic to $Y_m$, $T_m$, or $L_m$ according to `m % 3`. -/
theorem isSpectralExtremal_unique_structure {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    (m % 3 = 0 → Nonempty (nonIsolatedInduce G ≃g graphYm m)) ∧
      (m % 3 = 1 → Nonempty (nonIsolatedInduce G ≃g graphTm m)) ∧
      (m % 3 = 2 → Nonempty (nonIsolatedInduce G ≃g graphLm m)) := by
  obtain ⟨_, ⟨f⟩⟩ := claim_4_1_oddGirth_eq_five hm_even hm hG
  have hcase1 : ∀ v : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ v) →
      ∃ i : Fin 5, (nonIsolatedInduce G).Adj v (f i) := fun v hv ↦ by
    by_contra! hvS
    exact case2_impossible hm_even hm hG f v hv hvS
  exact case1_classification hm_even hm hG f hcase1

private lemma adjSpectralRadius_eq_of_nonIsolatedInduce_iso {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph W} [DecidableRel K.Adj]
    [Fintype W] (e : nonIsolatedInduce G ≃g K) :
    G.adjSpectralRadius = K.adjSpectralRadius := by
  rw [← adjSpectralRadius_nonIsolatedInduce G, e.adjSpectralRadius_eq]

private lemma isSpectralExtremal_of_le_extremal {V W : Type*} [Fintype V] [Fintype W] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {G₀ : SimpleGraph W} [DecidableRel G₀.Adj]
    (hG : IsTriangleFreeNonBipartiteOfSize m G) (hG₀ : IsSpectralExtremal m G₀)
    (heq : G.adjSpectralRadius = G₀.adjSpectralRadius) :
    IsSpectralExtremal m G :=
  (isSpectralExtremal_iff m G).mpr
    ⟨hG, fun _ H _ hH ↦ heq ▸ hG₀.adjSpectralRadius_le H hH⟩

/-- **Even-Size Triangle-Free Non-Bipartite Spectral Extremal Theorem**: for every even integer
`m ≥ 258` and every triangle-free non-bipartite finite simple graph `G` with `m` edges:
* (a) if `m = 3 * t` (`t ≥ 1`), then `ρ(G) ≤ ρ(Y_m)` with equality iff
  `nonIsolatedInduce G ≃g Y_m`;
* (b) if `m = 3 * t + 1` (`t ≥ 1`), then `ρ(G) ≤ ρ(T_m)` with equality iff
  `nonIsolatedInduce G ≃g T_m`;
* (c) if `m = 3 * t + 2` (`t ≥ 1`), then `ρ(G) ≤ ρ(L_m)` with equality iff
  `nonIsolatedInduce G ≃g L_m`. -/
theorem thm_main {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsTriangleFreeNonBipartiteOfSize m G) :
    ((∃ t ≥ 1, m = 3 * t) →
      G.adjSpectralRadius ≤ (graphYm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphYm m).adjSpectralRadius ↔
          Nonempty (nonIsolatedInduce G ≃g graphYm m))) ∧
    ((∃ t ≥ 1, m = 3 * t + 1) →
      G.adjSpectralRadius ≤ (graphTm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphTm m).adjSpectralRadius ↔
          Nonempty (nonIsolatedInduce G ≃g graphTm m))) ∧
    ((∃ t ≥ 1, m = 3 * t + 2) →
      G.adjSpectralRadius ≤ (graphLm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphLm m).adjSpectralRadius ↔
          Nonempty (nonIsolatedInduce G ≃g graphLm m))) := by
  obtain ⟨n, G₀, _, hG₀⟩ := exists_isSpectralExtremal hm_even (by omega)
  have huniq := isSpectralExtremal_unique_structure hm_even hm hG₀
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, _, rfl⟩
    obtain ⟨e₀⟩ := huniq.1 (by omega)
    have hρ₀ : G₀.adjSpectralRadius = (graphYm (3 * t)).adjSpectralRadius :=
      adjSpectralRadius_eq_of_nonIsolatedInduce_iso e₀
    refine ⟨hρ₀ ▸ hG₀.adjSpectralRadius_le G hG, fun heq ↦ ?_,
      fun ⟨e⟩ ↦ adjSpectralRadius_eq_of_nonIsolatedInduce_iso e⟩
    exact (isSpectralExtremal_unique_structure hm_even hm
      (isSpectralExtremal_of_le_extremal hG hG₀ (heq.trans hρ₀.symm))).1 (by omega)
  · rintro ⟨t, _, rfl⟩
    obtain ⟨e₀⟩ := huniq.2.1 (by omega)
    have hρ₀ : G₀.adjSpectralRadius = (graphTm (3 * t + 1)).adjSpectralRadius :=
      adjSpectralRadius_eq_of_nonIsolatedInduce_iso e₀
    refine ⟨hρ₀ ▸ hG₀.adjSpectralRadius_le G hG, fun heq ↦ ?_,
      fun ⟨e⟩ ↦ adjSpectralRadius_eq_of_nonIsolatedInduce_iso e⟩
    exact (isSpectralExtremal_unique_structure hm_even hm
      (isSpectralExtremal_of_le_extremal hG hG₀ (heq.trans hρ₀.symm))).2.1 (by omega)
  · rintro ⟨t, _, rfl⟩
    obtain ⟨e₀⟩ := huniq.2.2 (by omega)
    have hρ₀ : G₀.adjSpectralRadius = (graphLm (3 * t + 2)).adjSpectralRadius :=
      adjSpectralRadius_eq_of_nonIsolatedInduce_iso e₀
    refine ⟨hρ₀ ▸ hG₀.adjSpectralRadius_le G hG, fun heq ↦ ?_,
      fun ⟨e⟩ ↦ adjSpectralRadius_eq_of_nonIsolatedInduce_iso e⟩
    exact (isSpectralExtremal_unique_structure hm_even hm
      (isSpectralExtremal_of_le_extremal hG hG₀ (heq.trans hρ₀.symm))).2.2 (by omega)

/-- Isolated-vertex-free form of `thm_main`: when `∀ v, 0 < G.degree v`, equality holds iff
`G` itself is isomorphic to $Y_m$, $T_m$, or $L_m$. -/
theorem thm_main_of_degree_pos {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m)
    (hG : IsTriangleFreeNonBipartiteOfSize m G) (hdeg : ∀ v : V, 0 < G.degree v) :
    ((∃ t ≥ 1, m = 3 * t) →
      G.adjSpectralRadius ≤ (graphYm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphYm m).adjSpectralRadius ↔ Nonempty (G ≃g graphYm m))) ∧
    ((∃ t ≥ 1, m = 3 * t + 1) →
      G.adjSpectralRadius ≤ (graphTm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphTm m).adjSpectralRadius ↔ Nonempty (G ≃g graphTm m))) ∧
    ((∃ t ≥ 1, m = 3 * t + 2) →
      G.adjSpectralRadius ≤ (graphLm m).adjSpectralRadius ∧
        (G.adjSpectralRadius = (graphLm m).adjSpectralRadius ↔ Nonempty (G ≃g graphLm m))) := by
  have hiso := nonIsolatedInduceIsoSelf hdeg
  have hmain := thm_main hm_even hm hG
  have hiff : ∀ {W : Type} {K : SimpleGraph W},
      Nonempty (nonIsolatedInduce G ≃g K) ↔ Nonempty (G ≃g K) :=
    fun {_ _} ↦ ⟨fun ⟨e⟩ ↦ ⟨hiso.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨hiso.trans e⟩⟩
  exact ⟨fun ht ↦ ⟨(hmain.1 ht).1, (hmain.1 ht).2.trans hiff⟩,
    fun ht ↦ ⟨(hmain.2.1 ht).1, (hmain.2.1 ht).2.trans hiff⟩,
    fun ht ↦ ⟨(hmain.2.2 ht).1, (hmain.2.2 ht).2.trans hiff⟩⟩

/-! ### 3. Extremality of $Y_m, T_m, L_m$ and Unconditional Non-Degenerate Witnesses -/

/-- For even `m ≥ 258` divisible by `3`, `graphYm m` is spectrally extremal. -/
theorem isSpectralExtremal_graphYm {m : ℕ} (hm_even : Even m) (hm : 258 ≤ m) (hdvd : 3 ∣ m) :
    IsSpectralExtremal m (graphYm m) := by
  have hYm := graphYm_isTriangleFreeNonBipartiteOfSize hdvd (by omega)
  refine (isSpectralExtremal_iff m (graphYm m)).mpr ⟨hYm, fun _ H _ hH ↦ ?_⟩
  exact (thm_main hm_even hm hH).1 ⟨m / 3, by omega, by omega⟩ |>.1

/-- For even `m ≥ 258` with `m % 3 = 1`, `graphTm m` is spectrally extremal. -/
theorem isSpectralExtremal_graphTm {m : ℕ} (hm_even : Even m) (hm : 258 ≤ m) (hmod : m % 3 = 1) :
    IsSpectralExtremal m (graphTm m) := by
  have hTm := graphTm_isTriangleFreeNonBipartiteOfSize (by omega) hmod
  refine (isSpectralExtremal_iff m (graphTm m)).mpr ⟨hTm, fun _ H _ hH ↦ ?_⟩
  exact (thm_main hm_even hm hH).2.1 ⟨(m - 1) / 3, by omega, by omega⟩ |>.1

/-- For even `m ≥ 258` with `m % 3 = 2`, `graphLm m` is spectrally extremal. -/
theorem isSpectralExtremal_graphLm {m : ℕ} (hm_even : Even m) (hm : 258 ≤ m) (hmod : m % 3 = 2) :
    IsSpectralExtremal m (graphLm m) := by
  have hLm := graphLm_isTriangleFreeNonBipartiteOfSize hm_even (by omega)
  refine (isSpectralExtremal_iff m (graphLm m)).mpr ⟨hLm, fun _ H _ hH ↦ ?_⟩
  exact (thm_main hm_even hm hH).2.2 ⟨(m - 2) / 3, by omega, by omega⟩ |>.1

/-- Unconditional non-degenerate joint-hypothesis witness for `m = 258 ≡ 0 (mod 3)`: `graphYm 258`
is connected, has positive vertex degrees everywhere, and attains `IsSpectralExtremal 258`. -/
theorem witness_thm_main_mod0 :
    IsSpectralExtremal 258 (graphYm 258) ∧ (graphYm 258).Connected ∧
      ∀ v : YmVert 258, 0 < (graphYm 258).degree v :=
  ⟨isSpectralExtremal_graphYm (by decide) (by decide) (by decide),
    graphYm_connected (by decide), graphYm_degree_pos (by decide)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `m = 262 ≡ 1 (mod 3)`: `graphTm 262`
is connected, has positive vertex degrees everywhere, and attains `IsSpectralExtremal 262`. -/
theorem witness_thm_main_mod1 :
    IsSpectralExtremal 262 (graphTm 262) ∧ (graphTm 262).Connected ∧
      ∀ v : TmVert 262, 0 < (graphTm 262).degree v :=
  ⟨isSpectralExtremal_graphTm (by decide) (by decide) (by decide),
    graphTm_connected 262, graphTm_degree_pos 262⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `m = 260 ≡ 2 (mod 3)`: `graphLm 260`
is connected, has positive vertex degrees everywhere, and attains `IsSpectralExtremal 260`. -/
theorem witness_thm_main_mod2 :
    IsSpectralExtremal 260 (graphLm 260) ∧ (graphLm 260).Connected ∧
      ∀ v : LmVert 260, 0 < (graphLm 260).degree v :=
  ⟨isSpectralExtremal_graphLm (by decide) (by decide) (by decide),
    graphLm_connected (by decide), graphLm_degree_pos (by decide)⟩

end Papers.arxiv_2304_00716
