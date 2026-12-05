module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Maximum Containing Clique Size, Zykov Weights, and Symmetric Maximization

Foundational definitions and algebraic-combinatorial lemmas for Section 3 of Kirsch and Nir,
*A Localized Approach to Generalized Turán Problems* (`arXiv:2301.05678v2`), proved under
standard Lean axioms.

## Main declarations

* Maximum containing clique size $\alpha_G(T)$: `cliqueMaxCliqueSize`,
  `cliqueMaxCliqueSize_eq_sSup_isNClique`, `le_cliqueMaxCliqueSize_of_isNClique`,
  `exists_isNClique_card_eq_cliqueMaxCliqueSize`, `cliqueMaxCliqueSize_map_iso`,
  `cliqueMaxCliqueSize_le_of_cliqueFree`, `cliqueMaxCliqueSize_top`.
* Localized Zykov weight $w_G(T) = \alpha_G(T)^t / \binom{\alpha_G(T)}{t}$: `zykovAuxWeight`,
  `zykovWeight`, `zykovWeight_map_iso`, `zykovWeight_pos_of_isNClique`,
  `strictAntiOn_zykovAuxWeight`, `antitoneOn_zykovAuxWeight`, `zykovWeight_two_of_isNClique`.
* Edge pruning, multipartite clique counts, and symmetric polynomial maximization:
  `isNClique_deleteEdges_singleton_iff`, `sum_zykovWeight_deleteEdges_singleton`, `pruneGraph`,
  `zykovWeight_pruneGraph`, `partFinset`, `cliqueMaxCliqueSize_comap_top_eq`,
  `card_cliqueFinset_comap_top_fin`, `eq_pruneGraph_of_comap_top`, `sum_powersetCard_prod_const`,
  `sum_powersetCard_prod_le_choose_mul_div_pow`.

## Source correspondence

* §3 Theorem 3.1 (`thm:local_zykov`, lines 213–238) and §6 Conjecture 6.1 (`conj:frohmader`,
  lines 752–755) of `version2.tex`.
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Maximum Containing Clique Size $\alpha_G(T)$ -/

/-- The localized maximum clique size invariant $\alpha_G(T)$, defined on a simple graph `G` and
vertex finset `T` as the supremum of `k` for which `T` is contained in the vertex set of a
subgraph of `G` isomorphic to $K_k$ (`⊤ : SimpleGraph (Fin k)`). -/
noncomputable def cliqueMaxCliqueSize {V : Type*} (G : SimpleGraph V) (T : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ S : G.Subgraph, Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g S.coe) ∧
    (T : Set V) ⊆ S.verts}

/-- Definitional unfolding of `cliqueMaxCliqueSize`. -/
theorem cliqueMaxCliqueSize_def {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxCliqueSize G T = sSup {k : ℕ | ∃ S : G.Subgraph,
      Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by rfl

private lemma exists_subgraph_iso_top_iff_exists_isNClique {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (k : ℕ) :
    (∃ S : G.Subgraph, Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g S.coe) ∧ (T : Set V) ⊆ S.verts) ↔
      ∃ K : Finset V, G.IsNClique k K ∧ T ⊆ K := by
  constructor
  · rintro ⟨S, ⟨e⟩, hTS⟩
    let emb : Fin k ↪ V := ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩
    refine ⟨univ.map emb, ⟨fun u hu v hv huv ↦ ?_, by simp⟩, fun x hx ↦ ?_⟩
    · rcases mem_map.mp (mem_coe.mp hu) with ⟨i, _, rfl⟩
      rcases mem_map.mp (mem_coe.mp hv) with ⟨j, _, rfl⟩
      exact S.adj_sub ((S.coe_adj (e i) (e j)).mp
        (e.map_rel_iff.mpr fun h ↦ huv (congrArg emb h)))
    · refine mem_map.mpr ⟨e.symm ⟨x, hTS hx⟩, mem_univ _, ?_⟩
      change (e (e.symm ⟨x, hTS hx⟩)).1 = x; rw [e.apply_symm_apply]
  · rintro ⟨K, hK, hTK⟩
    classical
    let S : G.Subgraph := (⊤ : G.Subgraph).induce (K : Set V)
    let e₁ : Fin k ≃ ↥K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hK.card_eq])).symm
    let e₀ : Fin k ≃ ↥S.verts :=
      e₁.trans ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨S, ⟨{ toEquiv := e₀, map_rel_iff' := ?_ }⟩, hTK⟩
    intro i j; simp only [Subgraph.coe_adj, top_adj, ne_eq]
    exact ⟨fun h hij ↦ G.ne_of_adj h.2.2 (congrArg (fun x ↦ (e₀ x).1) hij), fun hij ↦
      ⟨(e₀ i).2, (e₀ j).2, hK.isClique (e₀ i).2 (e₀ j).2 (Subtype.coe_ne_coe.mpr
        (e₀.injective.ne hij))⟩⟩

/-- Characterization of `cliqueMaxCliqueSize` as the supremum of cardinalities of cliques
`S : Finset V` in `G` containing `T`. -/
theorem cliqueMaxCliqueSize_eq_sSup_isNClique {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxCliqueSize G T = sSup {k : ℕ | ∃ S : Finset V, G.IsNClique k S ∧ T ⊆ S} := by
  rw [cliqueMaxCliqueSize_def]; congr 1; ext k
  exact exists_subgraph_iso_top_iff_exists_isNClique G T k

private lemma bddAbove_cliqueMaxCliqueSize_set {V : Type*} [Finite V] (G : SimpleGraph V)
    (T : Finset V) : BddAbove {k : ℕ | ∃ S : Finset V, G.IsNClique k S ∧ T ⊆ S} := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun k ⟨S, hS, _⟩ ↦ hS.card_eq ▸ S.card_le_univ⟩

/-- Every `k`-clique `S` of a finite graph `G` with `T ⊆ S` has `k ≤ cliqueMaxCliqueSize G T`. -/
theorem le_cliqueMaxCliqueSize_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {T S : Finset V} {k : ℕ} (hS : G.IsNClique k S) (hTS : T ⊆ S) :
    k ≤ cliqueMaxCliqueSize G T :=
  cliqueMaxCliqueSize_eq_sSup_isNClique G T ▸ le_csSup (bddAbove_cliqueMaxCliqueSize_set G T)
    ⟨S, hS, hTS⟩

/-- Every `t`-clique `T` of a finite graph `G` satisfies `t ≤ cliqueMaxCliqueSize G T`. -/
theorem le_cliqueMaxCliqueSize_self {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (hT : G.IsNClique t T) : t ≤ cliqueMaxCliqueSize G T :=
  le_cliqueMaxCliqueSize_of_isNClique hT Subset.rfl

/-- In any finite graph `G`, `cliqueMaxCliqueSize G T ≤ Fintype.card V` for all `T`. -/
theorem cliqueMaxCliqueSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxCliqueSize G T ≤ Fintype.card V := by
  rw [cliqueMaxCliqueSize_eq_sSup_isNClique]
  by_cases hne : {k : ℕ | ∃ S : Finset V, G.IsNClique k S ∧ T ⊆ S}.Nonempty
  · exact csSup_le hne fun k ⟨S, hS, _⟩ ↦ hS.card_eq ▸ S.card_le_univ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Whenever `T` is a `t`-clique in a finite graph `G`, there exists a clique `S` of size
`cliqueMaxCliqueSize G T` in `G` containing `T`. -/
theorem exists_isNClique_card_eq_cliqueMaxCliqueSize {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} {T : Finset V} (hT : G.IsNClique t T) :
    ∃ S : Finset V, G.IsNClique (cliqueMaxCliqueSize G T) S ∧ T ⊆ S :=
  cliqueMaxCliqueSize_eq_sSup_isNClique G T ▸
    Nat.sSup_mem (s := {k : ℕ | ∃ S : Finset V, G.IsNClique k S ∧ T ⊆ S})
      ⟨t, T, hT, Subset.rfl⟩ (bddAbove_cliqueMaxCliqueSize_set G T)

/-- Monotonicity of `cliqueMaxCliqueSize` with respect to graph inclusion `G₁ ≤ G₂`. -/
theorem cliqueMaxCliqueSize_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (T : Finset V) : cliqueMaxCliqueSize G₁ T ≤ cliqueMaxCliqueSize G₂ T := by
  rw [cliqueMaxCliqueSize_eq_sSup_isNClique]
  by_cases hne : {k : ℕ | ∃ S : Finset V, G₁.IsNClique k S ∧ T ⊆ S}.Nonempty
  · exact csSup_le hne fun k ⟨S, hS, hTS⟩ ↦ le_cliqueMaxCliqueSize_of_isNClique (hS.mono hle) hTS
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Graph isomorphisms preserve `k`-cliques under `Finset.map`. -/
theorem isNClique_map_iso_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {k : ℕ} {S : Finset V} :
    G₂.IsNClique k (S.map e.toEquiv.toEmbedding) ↔ G₁.IsNClique k S := by
  rw [isNClique_iff, isNClique_iff, card_map]
  refine and_congr_left fun _ ↦ ⟨fun h u hu v hv huv ↦
    e.map_rel_iff.mp (h (mem_coe.mpr (mem_map_of_mem _ hu))
      (mem_coe.mpr (mem_map_of_mem _ hv)) (e.injective.ne huv)), fun h u hu v hv huv ↦ ?_⟩
  rcases mem_map.mp (mem_coe.mp hu) with ⟨a, ha, rfl⟩
  rcases mem_map.mp (mem_coe.mp hv) with ⟨b, hb, rfl⟩
  exact e.map_rel_iff.mpr (h ha hb fun hab ↦ huv (congrArg _ hab))

/-- Graph isomorphisms preserve `cliqueMaxCliqueSize`. -/
@[simp]
theorem cliqueMaxCliqueSize_map_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (T : Finset V) :
    cliqueMaxCliqueSize G₂ (T.map e.toEquiv.toEmbedding) = cliqueMaxCliqueSize G₁ T := by
  simp_rw [cliqueMaxCliqueSize_eq_sSup_isNClique]; congr 1; ext k
  exact ⟨fun ⟨S', hS', hTS'⟩ ↦ ⟨S'.map e.symm.toEquiv.toEmbedding,
    (isNClique_map_iso_iff e.symm).mpr hS', fun x hx ↦
      mem_map.mpr ⟨e x, hTS' (mem_map_of_mem _ hx), e.symm_apply_apply x⟩⟩,
    fun ⟨S, hS, hTS⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, (isNClique_map_iso_iff e).mpr hS,
      map_subset_map.mpr hTS⟩⟩

/-- In any $K_{r+1}$-free graph `G`, `cliqueMaxCliqueSize G T ≤ r` for every `T`. -/
theorem cliqueMaxCliqueSize_le_of_cliqueFree {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hfree : G.CliqueFree (r + 1)) (T : Finset V) : cliqueMaxCliqueSize G T ≤ r := by
  rw [cliqueMaxCliqueSize_eq_sSup_isNClique]
  by_cases hne : {k : ℕ | ∃ S : Finset V, G.IsNClique k S ∧ T ⊆ S}.Nonempty
  · refine csSup_le hne fun k ⟨S, hS, _⟩ ↦ ?_
    by_contra! hlt
    obtain ⟨S', hS'S, hS'card⟩ := S.exists_subset_card_eq (by rw [hS.card_eq]; omega : r + 1 ≤ #S)
    exact hfree S' ⟨hS.isClique.subset hS'S, hS'card⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- In `⊤ : SimpleGraph V`, `cliqueMaxCliqueSize (⊤ : SimpleGraph V) T = Fintype.card V`. -/
@[simp, grind =]
theorem cliqueMaxCliqueSize_top {V : Type*} [Fintype V] (T : Finset V) :
    cliqueMaxCliqueSize (⊤ : SimpleGraph V) T = Fintype.card V :=
  le_antisymm (cliqueMaxCliqueSize_le_card _ T) <| le_cliqueMaxCliqueSize_of_isNClique
    ((⊤ : SimpleGraph V).isNClique_iff.mpr ⟨fun _ _ _ _ h ↦ h, card_univ⟩) (subset_univ T)

/-! ### 2. Localized Zykov Weight $w_G(T)$ -/

/-- The auxiliary weight function $k^t / \binom{k}{t}$ for maximum containing clique size `k`. -/
noncomputable def zykovAuxWeight (t k : ℕ) : ℝ := (k : ℝ) ^ t / (k.choose t : ℝ)

/-- Definitional unfolding of `zykovAuxWeight`. -/
theorem zykovAuxWeight_def (t k : ℕ) : zykovAuxWeight t k = (k : ℝ) ^ t / (k.choose t : ℝ) := by
  rfl

/-- The localized Zykov clique weight $w_G(T) = \alpha_G(T)^t / \binom{\alpha_G(T)}{t}$. -/
noncomputable def zykovWeight {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) : ℝ :=
  zykovAuxWeight t (cliqueMaxCliqueSize G T)

/-- Definitional unfolding of `zykovWeight`. -/
theorem zykovWeight_def {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    zykovWeight G t T = zykovAuxWeight t (cliqueMaxCliqueSize G T) := by rfl

/-- Explicit ratio expansion of `zykovWeight`. -/
theorem zykovWeight_eq_div {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    zykovWeight G t T =
      (cliqueMaxCliqueSize G T : ℝ) ^ t / ((cliqueMaxCliqueSize G T).choose t : ℝ) := by rfl

/-- Graph isomorphisms preserve `zykovWeight`. -/
@[simp]
theorem zykovWeight_map_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (t : ℕ) (T : Finset V) :
    zykovWeight G₂ t (T.map e.toEquiv.toEmbedding) = zykovWeight G₁ t T := by
  rw [zykovWeight_def, zykovWeight_def, cliqueMaxCliqueSize_map_iso]

/-- For `1 ≤ t` and `t ≤ k`, `zykovAuxWeight t k` is strictly positive. -/
theorem zykovAuxWeight_pos {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) : 0 < zykovAuxWeight t k := by
  rw [zykovAuxWeight_def]
  exact div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) t) (Nat.cast_pos.mpr (Nat.choose_pos htk))

/-- For any `t`-clique `T` in a finite graph `G`, `0 < (cliqueMaxCliqueSize G T).choose t`. -/
theorem choose_cliqueMaxCliqueSize_pos_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} {T : Finset V} (hT : G.IsNClique t T) : 0 < (cliqueMaxCliqueSize G T).choose t :=
  Nat.choose_pos (le_cliqueMaxCliqueSize_self hT)

/-- For `1 ≤ t` and any `t`-clique `T` in a finite graph `G`, `zykovWeight G t T` is positive. -/
theorem zykovWeight_pos_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (ht : 1 ≤ t) (hT : G.IsNClique t T) : 0 < zykovWeight G t T :=
  zykovAuxWeight_pos ht (le_cliqueMaxCliqueSize_self hT)

private lemma cast_descFactorial_eq_prod_sub {t k : ℕ} (htk : t ≤ k) :
    (k.descFactorial t : ℝ) = ∏ i ∈ range t, ((k : ℝ) - (i : ℝ)) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), prod_range_succ, mul_comm,
      Nat.cast_sub (by omega)]

private lemma zykovAuxWeight_eq_factorial_mul_prod {t k : ℕ} (htk : t ≤ k) :
    zykovAuxWeight t k =
      (t.factorial : ℝ) * ∏ i ∈ range t, ((k : ℝ) / ((k : ℝ) - (i : ℝ))) := by
  rw [zykovAuxWeight_def]
  have hfact : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  have hdesc : (k.choose t : ℝ) * (t.factorial : ℝ) = ∏ i ∈ range t, ((k : ℝ) - (i : ℝ)) := by
    rw [← Nat.cast_mul, mul_comm (k.choose t), ← Nat.descFactorial_eq_factorial_mul_choose,
      cast_descFactorial_eq_prod_sub htk]
  rw [(eq_div_iff hfact).mpr hdesc, show (k : ℝ) ^ t = ∏ _i ∈ range t, (k : ℝ) by simp,
    div_div_eq_mul_div, mul_comm, mul_div_assoc, prod_div_distrib]

/-- For `2 ≤ t`, `zykovAuxWeight t` is strictly decreasing on `{k : ℕ | t ≤ k}`. -/
theorem strictAntiOn_zykovAuxWeight {t : ℕ} (ht : 2 ≤ t) :
    StrictAntiOn (zykovAuxWeight t) {k : ℕ | t ≤ k} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hk₁' : t ≤ k₁ := hk₁
  have hk₂' : t ≤ k₂ := hk₂
  rw [zykovAuxWeight_eq_factorial_mul_prod hk₁', zykovAuxWeight_eq_factorial_mul_prod hk₂']
  refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr t.factorial_pos)
  let f : ℕ → ℕ → ℝ := fun k i ↦ (k : ℝ) / ((k : ℝ) - (i : ℝ))
  have hf_pos : ∀ k, t ≤ k → ∀ i ∈ range t, 0 < f k i := fun k hk i hi ↦ by
    have hi_lt : (i : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le (mem_range.mp hi) hk)
    exact div_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  have hrew : ∀ k i : ℕ, 0 < (k : ℝ) - (i : ℝ) → f k i = 1 + (i : ℝ) / ((k : ℝ) - (i : ℝ)) :=
    fun k i hpos ↦ by dsimp only [f]; field_simp [hpos.ne']; ring
  have hf_le : ∀ i ∈ range t, f k₂ i ≤ f k₁ i := fun i hi ↦ by
    have hi₁ : 0 < (k₁ : ℝ) - (i : ℝ) := by
      linarith [show (i : ℝ) < (k₁ : ℝ) from
        Nat.cast_lt.mpr (lt_of_lt_of_le (mem_range.mp hi) hk₁')]
    have hi₂ : 0 < (k₂ : ℝ) - (i : ℝ) := by
      linarith [show (i : ℝ) < (k₂ : ℝ) from
        Nat.cast_lt.mpr (lt_of_lt_of_le (mem_range.mp hi) hk₂')]
    rw [hrew k₂ i hi₂, hrew k₁ i hi₁]
    have hk12 : (k₁ : ℝ) - (i : ℝ) ≤ (k₂ : ℝ) - (i : ℝ) := by
      linarith [show (k₁ : ℝ) ≤ (k₂ : ℝ) from Nat.cast_le.mpr hlt.le]
    exact add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg i) hi₁ hk12) 1
  have h1_mem : 1 ∈ range t := mem_range.mpr (by omega)
  have hf1_lt : f k₂ 1 < f k₁ 1 := by
    have hi₁ : 0 < (k₁ : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (k₁ : ℝ) by exact_mod_cast le_trans ht hk₁']
    have hi₂ : 0 < (k₂ : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (k₂ : ℝ) by exact_mod_cast le_trans ht hk₂']
    rw [hrew k₂ 1 (by push_cast; exact hi₂), hrew k₁ 1 (by push_cast; exact hi₁)]
    push_cast
    have hk12 : (k₁ : ℝ) - 1 < (k₂ : ℝ) - 1 := by
      linarith [show (k₁ : ℝ) < (k₂ : ℝ) from Nat.cast_lt.mpr hlt]
    exact add_lt_add_right (one_div_lt_one_div_of_lt hi₁ hk12) 1
  rw [← insert_erase h1_mem, prod_insert (notMem_erase 1 _), prod_insert (notMem_erase 1 _)]
  have hrest_pos : 0 < ∏ i ∈ (range t).erase 1, f k₂ i :=
    Finset.prod_pos fun i hi ↦ hf_pos k₂ hk₂' i (erase_subset 1 _ hi)
  have hrest_le : ∏ i ∈ (range t).erase 1, f k₂ i ≤ ∏ i ∈ (range t).erase 1, f k₁ i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos k₂ hk₂' i (erase_subset 1 _ hi)).le)
      (fun i hi ↦ hf_le i (erase_subset 1 _ hi))
  exact (mul_lt_mul_of_pos_right hf1_lt hrest_pos).trans_le
    (mul_le_mul_of_nonneg_left hrest_le (hf_pos k₁ hk₁' 1 h1_mem).le)

/-- For `1 ≤ t`, `zykovAuxWeight t` is nonincreasing on `{k : ℕ | t ≤ k}`. -/
theorem antitoneOn_zykovAuxWeight {t : ℕ} (ht : 1 ≤ t) :
    AntitoneOn (zykovAuxWeight t) {k : ℕ | t ≤ k} := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · intro k₁ hk₁ k₂ hk₂ _
    have hk₁' : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by change 1 ≤ k₁ at hk₁; omega)
    have hk₂' : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by change 1 ≤ k₂ at hk₂; omega)
    simp [zykovAuxWeight_def, hk₁', hk₂']
  · exact (strictAntiOn_zykovAuxWeight ht2).antitoneOn

/-- At `t = 2` and `2 ≤ k`, `zykovAuxWeight 2 k = 2 * (k / (k - 1))`. -/
theorem zykovAuxWeight_two {k : ℕ} (hk : 2 ≤ k) :
    zykovAuxWeight 2 k = 2 * ((k : ℝ) / ((k : ℝ) - 1)) := by
  rw [zykovAuxWeight_eq_factorial_mul_prod hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.factorial_two, prod_range_succ, prod_range_one]; push_cast; simp [hk0]

/-- For every `2`-clique `T` in a finite graph `G`,
`zykovWeight G 2 T = 2 * (cliqueMaxCliqueSize G T / (cliqueMaxCliqueSize G T - 1))`. -/
theorem zykovWeight_two_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsNClique 2 T) :
    zykovWeight G 2 T =
      2 * ((cliqueMaxCliqueSize G T : ℝ) / ((cliqueMaxCliqueSize G T : ℝ) - 1)) :=
  zykovAuxWeight_two (le_cliqueMaxCliqueSize_self hT)

/-! ### 3. Edge Deletion, Edge Pruning, and Complete Multipartite Clique Counts -/

/-- Deleting a single edge `e` that is contained in no `t`-clique (`2 ≤ t`) preserves all
`k`-cliques for `k ≥ t`. -/
theorem isNClique_deleteEdges_singleton_iff {V : Type*} (G : SimpleGraph V)
    {t k : ℕ} (ht : 2 ≤ t) (hk : t ≤ k) {e : Sym2 V}
    (he : ∀ T : Finset V, G.IsNClique t T → ¬ ∀ x ∈ e, x ∈ T) {S : Finset V} :
    (G.deleteEdges {e}).IsNClique k S ↔ G.IsNClique k S := by
  classical
  refine ⟨fun hS ↦ hS.mono (G.deleteEdges_le {e}), fun hS ↦ ⟨fun u hu v hv huv ↦ ?_, hS.card_eq⟩⟩
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hS.isClique hu hv huv, fun hse ↦ ?_⟩
  have hpair_sub : ({u, v} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨mem_coe.mp hu, singleton_subset_iff.mpr (mem_coe.mp hv)⟩
  obtain ⟨R, hR_sub, hR_card⟩ := exists_subset_card_eq (by
    rw [card_sdiff_of_subset hpair_sub, hS.card_eq, card_pair huv]; omega :
    t - 2 ≤ #(S \ {u, v}))
  have hdisj : Disjoint ({u, v} : Finset V) R :=
    Finset.disjoint_left.mpr fun x hxpair hxR ↦ (mem_sdiff.mp (hR_sub hxR)).2 hxpair
  have hmem_e : ∀ x ∈ e, x ∈ {u, v} ∪ R := fun x hx ↦ by
    rw [← hse, Sym2.mem_iff] at hx
    rcases hx with hxu | hxv
    · rw [hxu]; exact mem_union_left R (mem_insert_self u {v})
    · rw [hxv]; exact mem_union_left R (mem_insert_of_mem (mem_singleton_self v))
  exact he ({u, v} ∪ R) ⟨hS.isClique.subset (union_subset hpair_sub (hR_sub.trans sdiff_subset)),
    by rw [card_union_of_disjoint hdisj, card_pair huv, hR_card]; omega⟩ hmem_e

/-- Deleting an edge `e` contained in no `t`-clique (`2 ≤ t`) preserves `cliqueFinset t`. -/
theorem cliqueFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {e : Sym2 V}
    [DecidableRel (G.deleteEdges {e}).Adj]
    (he : ∀ T : Finset V, G.IsNClique t T → ¬ ∀ x ∈ e, x ∈ T) :
    (G.deleteEdges {e}).cliqueFinset t = G.cliqueFinset t := by
  ext T; simp only [mem_cliqueFinset_iff, isNClique_deleteEdges_singleton_iff G ht le_rfl he]

/-- Deleting an edge `e` contained in no `t`-clique (`2 ≤ t`) preserves `zykovWeight` on every
`t`-clique `T` of `G`. -/
theorem zykovWeight_deleteEdges_singleton {V : Type*} [Finite V] (G : SimpleGraph V) {t : ℕ}
    (ht : 2 ≤ t) {e : Sym2 V} (he : ∀ T' : Finset V, G.IsNClique t T' → ¬ ∀ x ∈ e, x ∈ T')
    {T : Finset V} (hT : G.IsNClique t T) :
    zykovWeight (G.deleteEdges {e}) t T = zykovWeight G t T := by
  rw [zykovWeight_def, zykovWeight_def]; congr 1
  obtain ⟨S, hS, hTS⟩ := exists_isNClique_card_eq_cliqueMaxCliqueSize hT
  exact le_antisymm (cliqueMaxCliqueSize_mono (G.deleteEdges_le {e}) T)
    (le_cliqueMaxCliqueSize_of_isNClique
      ((isNClique_deleteEdges_singleton_iff G ht (le_cliqueMaxCliqueSize_self hT) he).mpr hS) hTS)

/-- Deleting an edge `e` contained in no `t`-clique (`2 ≤ t`) preserves the total Zykov sum. -/
theorem sum_zykovWeight_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {e : Sym2 V}
    [DecidableRel (G.deleteEdges {e}).Adj]
    (he : ∀ T : Finset V, G.IsNClique t T → ¬ ∀ x ∈ e, x ∈ T) :
    ∑ T ∈ (G.deleteEdges {e}).cliqueFinset t, zykovWeight (G.deleteEdges {e}) t T =
      ∑ T ∈ G.cliqueFinset t, zykovWeight G t T := by
  rw [cliqueFinset_deleteEdges_singleton G ht he]
  exact sum_congr rfl fun T hT ↦
    zykovWeight_deleteEdges_singleton G ht he (mem_cliqueFinset_iff.mp hT)

/-- The `t`-clique-pruned subgraph of `G`, retaining only edges of `G` whose endpoints lie in at
least one `t`-clique of `G`. -/
def pruneGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph V where
  Adj u v := let _ := Classical.decRel G.Adj; G.Adj u v ∧ ∃ T ∈ G.cliqueFinset t, u ∈ T ∧ v ∈ T
  symm.symm _ _ h := ⟨h.1.symm, let ⟨T, hT, hu, hv⟩ := h.2; ⟨T, hT, hv, hu⟩⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Adjacency characterization for `pruneGraph`. -/
@[simp]
theorem pruneGraph_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (u v : V) :
    (pruneGraph G t).Adj u v ↔ G.Adj u v ∧ ∃ T : Finset V, G.IsNClique t T ∧ u ∈ T ∧ v ∈ T := by
  change (let _ := Classical.decRel G.Adj
    G.Adj u v ∧ ∃ T ∈ G.cliqueFinset t, u ∈ T ∧ v ∈ T) ↔ _
  simp only [mem_cliqueFinset_iff]

/-- `pruneGraph G t` is a spanning subgraph of `G`. -/
theorem pruneGraph_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ) :
    pruneGraph G t ≤ G := fun _ _ h ↦ h.1

/-- For `2 ≤ t ≤ k`, `pruneGraph G t` has the exact same `k`-cliques as `G`. -/
theorem isNClique_pruneGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t k : ℕ} (ht : 2 ≤ t) (hk : t ≤ k) {S : Finset V} :
    (pruneGraph G t).IsNClique k S ↔ G.IsNClique k S := by
  refine ⟨fun hS ↦ hS.mono (pruneGraph_le G t), fun hS ↦ ⟨fun u hu v hv huv ↦ ?_, hS.card_eq⟩⟩
  rw [pruneGraph_adj]
  have hpair_sub : ({u, v} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨mem_coe.mp hu, singleton_subset_iff.mpr (mem_coe.mp hv)⟩
  obtain ⟨R, hR_sub, hR_card⟩ := exists_subset_card_eq (by
    rw [card_sdiff_of_subset hpair_sub, hS.card_eq, card_pair huv]; omega :
    t - 2 ≤ #(S \ {u, v}))
  have hdisj : Disjoint ({u, v} : Finset V) R :=
    Finset.disjoint_left.mpr fun x hxpair hxR ↦ (mem_sdiff.mp (hR_sub hxR)).2 hxpair
  exact ⟨hS.isClique hu hv huv, {u, v} ∪ R,
    ⟨hS.isClique.subset (union_subset hpair_sub (hR_sub.trans sdiff_subset)),
      by rw [card_union_of_disjoint hdisj, card_pair huv, hR_card]; omega⟩,
    mem_union_left R (mem_insert_self u {v}),
    mem_union_left R (mem_insert_of_mem (mem_singleton_self v))⟩

/-- `pruneGraph G t` preserves `cliqueMaxCliqueSize` on every `t`-clique (`2 ≤ t`). -/
theorem cliqueMaxCliqueSize_pruneGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) {T : Finset V} (hT : G.IsNClique t T) :
    cliqueMaxCliqueSize (pruneGraph G t) T = cliqueMaxCliqueSize G T := by
  refine le_antisymm (cliqueMaxCliqueSize_mono (pruneGraph_le G t) T) ?_
  obtain ⟨S, hS, hTS⟩ := exists_isNClique_card_eq_cliqueMaxCliqueSize hT
  exact le_cliqueMaxCliqueSize_of_isNClique
    ((isNClique_pruneGraph_iff G ht (le_cliqueMaxCliqueSize_self hT)).mpr hS) hTS

/-- `pruneGraph G t` preserves `zykovWeight` on every `t`-clique (`2 ≤ t`). -/
theorem zykovWeight_pruneGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) {T : Finset V} (hT : G.IsNClique t T) :
    zykovWeight (pruneGraph G t) t T = zykovWeight G t T := by
  rw [zykovWeight_def, zykovWeight_def, cliqueMaxCliqueSize_pruneGraph G ht hT]

/-- Every edge of `pruneGraph G t` (`2 ≤ t`) lies in a `t`-clique of `pruneGraph G t`. -/
theorem exists_isNClique_of_pruneGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) {u v : V} (hadj : (pruneGraph G t).Adj u v) :
    ∃ T : Finset V, (pruneGraph G t).IsNClique t T ∧ u ∈ T ∧ v ∈ T := by
  obtain ⟨_, T, hT, hu, hv⟩ := (pruneGraph_adj G t u v).mp hadj
  exact ⟨T, (isNClique_pruneGraph_iff G ht le_rfl).mpr hT, hu, hv⟩

/-- The `i`-th fiber finset `{v ∈ univ | p v = i}` of a vertex partition map `p : V → Fin r`. -/
def partFinset {V : Type*} [Fintype V] {r : ℕ} (p : V → Fin r) (i : Fin r) : Finset V :=
  univ.filter (fun v ↦ p v = i)

/-- Definitional unfolding of `partFinset`. -/
theorem partFinset_def {V : Type*} [Fintype V] {r : ℕ} (p : V → Fin r) (i : Fin r) :
    partFinset p i = univ.filter (fun v ↦ p v = i) := by rfl

/-- Membership in `partFinset p i`. -/
@[simp]
theorem mem_partFinset_iff {V : Type*} [Fintype V] {r : ℕ} {p : V → Fin r} {i : Fin r}
    {v : V} : v ∈ partFinset p i ↔ p v = i := by simp [partFinset_def]

/-- The fiber cardinalities `#(partFinset p i)` sum to `Fintype.card V`. -/
theorem sum_card_partFinset {V : Type*} [Fintype V] {r : ℕ} (p : V → Fin r) :
    ∑ i : Fin r, #(partFinset p i) = Fintype.card V := by
  simpa [partFinset_def] using (Finset.card_eq_sum_card_fiberwise (f := p)
    (s := (univ : Finset V)) (t := (univ : Finset (Fin r))) fun _ _ ↦ mem_univ _).symm

/-- Any `r`-partite graph `SimpleGraph.comap p ⊤` is `K_{m+1}`-free for `r ≤ m`. -/
theorem cliqueFree_comap_top_fin {V : Type*} {r m : ℕ} (p : V → Fin r) (hm : r ≤ m) :
    (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).CliqueFree (m + 1) := by
  intro K hK
  have hlt : #(univ : Finset (Fin r)) < #K := by rw [card_univ, Fintype.card_fin, hK.2]; omega
  obtain ⟨u, hu, v, hv, hne, hp⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    fun x _ ↦ mem_univ (p x)
  exact hK.1 hu hv hne hp

private lemma exists_isNClique_comap_top_of_nonempty {V : Type*} [Fintype V]
    {r : ℕ} (p : V → Fin r) (hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty)
    (S : Finset (Fin r)) :
    ∃ K : Finset V,
      (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).IsNClique #S K ∧ K.image p = S := by
  classical
  let f : S → V := fun i ↦ (hp_ne i.1).choose
  have hf_mem : ∀ i : S, p (f i) = i.1 := fun i ↦ mem_partFinset_iff.mp (hp_ne i.1).choose_spec
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦
    Subtype.ext (by rw [← hf_mem i₁, ← hf_mem i₂, hEq])
  refine ⟨univ.image f, ⟨fun x hx y hy hxy hp ↦ ?_,
    by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]⟩, ?_⟩
  · rcases mem_image.mp (mem_coe.mp hx) with ⟨i₁, _, rfl⟩
    rcases mem_image.mp (mem_coe.mp hy) with ⟨i₂, _, rfl⟩
    exact hxy (congrArg f (Subtype.ext (by rwa [hf_mem i₁, hf_mem i₂] at hp)))
  · ext i; simp only [mem_image, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hpj⟩ ↦ by rwa [← hpj, hf_mem ⟨j, hj⟩],
      fun hi ↦ ⟨f ⟨i, hi⟩, ⟨i, hi, rfl⟩, hf_mem ⟨i, hi⟩⟩⟩

/-- In `SimpleGraph.comap p ⊤` with nonempty parts (`t ≤ r`), every `t`-clique has maximum
containing clique size `r`. -/
theorem cliqueMaxCliqueSize_comap_top_eq {V : Type*} [Fintype V]
    {t r : ℕ} (htr : t ≤ r) {p : V → Fin r}
    (hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty) {T : Finset V}
    (hT : (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).IsNClique t T) :
    cliqueMaxCliqueSize (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) T = r := by
  classical
  refine le_antisymm
    (cliqueMaxCliqueSize_le_of_cliqueFree (cliqueFree_comap_top_fin p le_rfl) T) ?_
  have hinj : Set.InjOn p (T : Set V) :=
    fun u hu v hv hp ↦ by_contra fun huv ↦ hT.isClique hu hv huv hp
  have himg_card : #(T.image p) = t := (card_image_of_injOn hinj).trans hT.card_eq
  obtain ⟨K_rest, hK_rest_cl, hK_rest_img⟩ :=
    exists_isNClique_comap_top_of_nonempty p hp_ne (univ \ T.image p)
  have hdisj_img : Disjoint (T.image p) (K_rest.image p) :=
    hK_rest_img ▸ disjoint_sdiff_self_right
  have hdisj : Disjoint T K_rest := Finset.disjoint_left.mpr fun v hvT hvK ↦
    Finset.disjoint_left.mp hdisj_img (mem_image_of_mem p hvT) (mem_image_of_mem p hvK)
  refine le_cliqueMaxCliqueSize_of_isNClique (S := T ∪ K_rest)
    ⟨fun u hu v hv huv hp ↦ ?_, ?_⟩ subset_union_left
  · rcases mem_union.mp (mem_coe.mp hu) with huT | huK <;>
      rcases mem_union.mp (mem_coe.mp hv) with hvT | hvK
    · exact hT.isClique huT hvT huv hp
    · exact Finset.disjoint_left.mp hdisj_img (mem_image_of_mem p huT)
        (hp.symm ▸ mem_image_of_mem p hvK)
    · exact Finset.disjoint_left.mp hdisj_img (hp ▸ mem_image_of_mem p hvT)
        (mem_image_of_mem p huK)
    · exact hK_rest_cl.isClique huK hvK huv hp
  · rw [card_union_of_disjoint hdisj, hT.card_eq, hK_rest_cl.card_eq,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, himg_card]; omega

/-- The number of `k`-cliques in `SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))` equals the `k`-th
elementary symmetric polynomial in the part sizes `#(partFinset p i)`. -/
theorem card_cliqueFinset_comap_top_fin {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (p : V → Fin r) (k : ℕ) :
    #((SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).cliqueFinset k) =
      ∑ S ∈ (univ : Finset (Fin r)).powersetCard k, ∏ i ∈ S, #(partFinset p i) := by
  let choiceImage (S : Finset (Fin r)) : Finset (Finset V) :=
    (S.pi (partFinset p)).image (fun f ↦ S.attach.image (fun i ↦ f i.1 i.2))
  have himg (S : Finset (Fin r)) (f : ∀ i ∈ S, V) (hf : f ∈ S.pi (partFinset p)) :
      (S.attach.image (fun i ↦ f i.1 i.2)).image p = S := by
    ext i; simp only [mem_image, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ by rwa [← h, mem_partFinset_iff.mp (mem_pi.mp hf j hj)],
      fun hi ↦ ⟨f i hi, ⟨i, hi, rfl⟩, mem_partFinset_iff.mp (mem_pi.mp hf i hi)⟩⟩
  have hdecomp : (SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))).cliqueFinset k =
      ((univ : Finset (Fin r)).powersetCard k).biUnion choiceImage := by
    ext K; rw [mem_cliqueFinset_iff, isNClique_iff, mem_biUnion]
    constructor
    · rintro ⟨hcl, hcard⟩
      have hinj : Set.InjOn p (K : Set V) :=
        fun u hu v hv hp ↦ by_contra fun huv ↦ hcl hu hv huv hp
      refine ⟨K.image p, mem_powersetCard.mpr ⟨subset_univ _,
        (card_image_of_injOn hinj).trans hcard⟩, ?_⟩
      have hex : ∀ i ∈ K.image p, ∃ v ∈ K, p v = i := fun _ hi ↦ mem_image.mp hi
      let f : ∀ i ∈ K.image p, V := fun i hi ↦ (hex i hi).choose
      refine mem_image.mpr ⟨f, mem_pi.mpr fun i hi ↦
        mem_partFinset_iff.mpr (hex i hi).choose_spec.2, Finset.ext fun v ↦ ?_⟩
      rw [mem_image]
      refine ⟨fun ⟨i, _, hv⟩ ↦ hv ▸ (hex i.1 i.2).choose_spec.1, fun hvK ↦ ?_⟩
      have hpv : p v ∈ K.image p := mem_image_of_mem p hvK
      exact ⟨⟨p v, hpv⟩, mem_attach _ _,
        hinj (hex (p v) hpv).choose_spec.1 hvK (hex (p v) hpv).choose_spec.2⟩
    · rintro ⟨S, hS, hK⟩
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hK
      have hf_mem : ∀ (i : Fin r) (hi : i ∈ S), p (f i hi) = i :=
        fun i hi ↦ mem_partFinset_iff.mp (mem_pi.mp hf i hi)
      have hfinj : Function.Injective (fun i : S ↦ f i.1 i.2) := fun i₁ i₂ hEq ↦
        Subtype.ext (by dsimp only at hEq; rw [← hf_mem i₁.1 i₁.2, ← hf_mem i₂.1 i₂.2, hEq])
      refine ⟨fun u hu v hv huv hp ↦ ?_,
        by rw [card_image_of_injective _ hfinj, card_attach, (mem_powersetCard.mp hS).2]⟩
      rcases mem_image.mp (mem_coe.mp hu) with ⟨i₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hv) with ⟨i₂, _, rfl⟩
      exact huv (congrArg (fun i : S ↦ f i.1 i.2)
        (Subtype.ext (by rwa [hf_mem i₁.1 i₁.2, hf_mem i₂.1 i₂.2] at hp)))
  have hdisj : Set.PairwiseDisjoint ↑((univ : Finset (Fin r)).powersetCard k) choiceImage := by
    intro S₁ _ S₂ _ hne; refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ hne ?_
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.mp hK₁; obtain ⟨f₂, hf₂, hEq⟩ := mem_image.mp hK₂
    rw [← himg S₁ f₁ hf₁, ← hEq, himg S₂ f₂ hf₂]
  rw [hdecomp, card_biUnion hdisj]
  refine sum_congr rfl fun S _ ↦ ?_
  have hinj : Set.InjOn (fun f : ∀ i ∈ S, V ↦ S.attach.image (fun i ↦ f i.1 i.2))
      ↑(S.pi (partFinset p)) := by
    intro f₁ hf₁ f₂ hf₂ hEq; dsimp only at hEq; funext i hi
    have hmem : f₁ i hi ∈ S.attach.image (fun j ↦ f₂ j.1 j.2) :=
      hEq ▸ mem_image.mpr ⟨⟨i, hi⟩, mem_attach S ⟨i, hi⟩, rfl⟩
    obtain ⟨⟨j, hj⟩, _, hjEq⟩ := mem_image.mp hmem
    have hij : j = i := by
      rw [← mem_partFinset_iff.mp (mem_pi.mp hf₁ i hi),
        ← mem_partFinset_iff.mp (mem_pi.mp hf₂ j hj), hjEq]
    subst hij; exact hjEq.symm
  rw [card_image_of_injOn hinj, card_pi]

/-- If `pruneGraph G t` is complete `r`-partite with `2 ≤ t ≤ r` and nonempty parts, then no edges
were pruned (`G = pruneGraph G t`). -/
theorem eq_pruneGraph_of_comap_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t r : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) {p : V → Fin r}
    (hp_ne : ∀ i : Fin r, (partFinset p i).Nonempty)
    (hprune : pruneGraph G t = SimpleGraph.comap p (⊤ : SimpleGraph (Fin r))) :
    G = pruneGraph G t := by
  refine le_antisymm ?_ (pruneGraph_le G t)
  intro u v huv; by_contra hnot
  have hp_eq : p u = p v := by
    rw [hprune] at hnot; simpa [comap_adj, top_adj, not_not] using hnot
  let i₀ : Fin r := p u
  obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega :
      t - 2 ≤ #(univ.erase i₀))
  obtain ⟨K_I, hKI_cl, hKI_img⟩ := exists_isNClique_comap_top_of_nonempty p hp_ne I
  have hi₀_notMem : i₀ ∉ I := fun h ↦ notMem_erase i₀ univ (hI_sub h)
  have hu_notMem : u ∉ K_I := fun huK ↦ hi₀_notMem (hKI_img ▸ mem_image_of_mem p huK)
  have hv_notMem : v ∉ K_I :=
    fun hvK ↦ hi₀_notMem (hKI_img ▸ mem_image.mpr ⟨v, hvK, hp_eq.symm⟩)
  have hKI_G : G.IsNClique (t - 2) K_I := by
    rw [hI_card, ← hprune] at hKI_cl; exact hKI_cl.mono (pruneGraph_le G t)
  have hadj_u : ∀ w ∈ K_I, G.Adj u w := fun w hw ↦ pruneGraph_le G t <| by
    rw [hprune, comap_adj, top_adj]
    exact fun h ↦ hi₀_notMem (hKI_img ▸ mem_image.mpr ⟨w, hw, h.symm⟩)
  have hadj_v : ∀ w ∈ K_I, G.Adj v w := fun w hw ↦ pruneGraph_le G t <| by
    rw [hprune, comap_adj, top_adj]
    exact fun h ↦ hi₀_notMem (hKI_img ▸ mem_image.mpr ⟨w, hw, (hp_eq.trans h).symm⟩)
  have hv_cl : G.IsNClique (t - 2 + 1) (insert v K_I) :=
    ⟨by rw [coe_insert]; exact hKI_G.isClique.insert fun w hw _ ↦ hadj_v w hw,
      by rw [card_insert_of_notMem hv_notMem, hKI_G.card_eq]⟩
  have hu_notMem_ins : u ∉ insert v K_I := by rw [mem_insert, not_or]; exact ⟨huv.ne, hu_notMem⟩
  have hT_cl : G.IsNClique t (insert u (insert v K_I)) :=
    ⟨by rw [coe_insert]; exact hv_cl.isClique.insert fun w hw _ ↦
          (mem_insert.mp hw).elim (· ▸ huv) (hadj_u w),
      by rw [card_insert_of_notMem hu_notMem_ins, hv_cl.card_eq]; omega⟩
  exact hnot ((pruneGraph_adj G t u v).mpr ⟨huv, insert u (insert v K_I), hT_cl,
    mem_insert_self u _, mem_insert_of_mem (mem_insert_self v _)⟩)

/-! ### 4. Elementary Symmetric Polynomial Maximization -/

private lemma sum_powersetCard_succ_insert_prod {ι : Type*} [DecidableEq ι] {a : ι}
    {s : Finset ι} (ha : a ∉ s) (k : ℕ) (z : ι → ℝ) :
    ∑ S ∈ (insert a s).powersetCard (k + 1), ∏ i ∈ S, z i =
      (∑ S ∈ s.powersetCard (k + 1), ∏ i ∈ S, z i) +
        z a * ∑ S ∈ s.powersetCard k, ∏ i ∈ S, z i := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) :=
    Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact ha ((mem_powersetCard.mp hS₁).1 (mem_insert_self a T))
  have hinj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset ι)) := fun S₁ h₁ S₂ h₂ hEq ↦ by
    rw [← erase_insert fun h ↦ ha ((mem_powersetCard.mp (mem_coe.mp h₁)).1 h), hEq,
      erase_insert fun h ↦ ha ((mem_powersetCard.mp (mem_coe.mp h₂)).1 h)]
  rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun S hS ↦ prod_insert fun h ↦
    ha ((mem_powersetCard.mp hS).1 h))

private lemma sum_powersetCard_prod_pair_split {r t : ℕ} (ht : 2 ≤ t) {i j : Fin r}
    (hij : i ≠ j) (z : Fin r → ℝ) :
    ∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ a ∈ S, z a =
      (∑ S ∈ ((univ.erase i).erase j).powersetCard t, ∏ a ∈ S, z a) +
        (z i + z j) * (∑ S ∈ ((univ.erase i).erase j).powersetCard (t - 1), ∏ a ∈ S, z a) +
        (z i * z j) * (∑ S ∈ ((univ.erase i).erase j).powersetCard (t - 2), ∏ a ∈ S, z a) := by
  let U : Finset (Fin r) := (univ.erase i).erase j
  have hjU : j ∉ U := notMem_erase j _
  have hi_mem : i ∉ insert j U := by
    rw [mem_insert, not_or]; exact ⟨hij, fun h ↦ notMem_erase i univ (erase_subset j _ h)⟩
  have huniv : (univ : Finset (Fin r)) = insert i (insert j U) := by
    rw [insert_erase (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), insert_erase (mem_univ i)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm 2 m]; conv_lhs => rw [huniv]
  rw [sum_powersetCard_succ_insert_prod hi_mem (m + 1) z,
    sum_powersetCard_succ_insert_prod hjU (m + 1) z,
    sum_powersetCard_succ_insert_prod hjU m z]
  simp only [Nat.add_sub_cancel]; rw [show m + 2 - 1 = m + 1 by omega]; ring

/-- Evaluating the `t`-th elementary symmetric polynomial on `Fin r` at a constant vector `c`. -/
theorem sum_powersetCard_prod_const {r t : ℕ} (c : ℝ) :
    ∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ _i ∈ S, c = (r.choose t : ℝ) * c ^ t := by
  rw [sum_congr rfl fun S hS ↦ by rw [prod_const, (mem_powersetCard.mp hS).2], sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Elementary Symmetric Polynomial Maximization (Maclaurin Inequality with Equality)**:
for `2 ≤ t ≤ r`, `0 < S₀`, and nonnegative reals `x : Fin r → ℝ` summing to `S₀`,
`∑ S ∈ univ.powersetCard t, ∏ i ∈ S, x i ≤ (r.choose t : ℝ) * (S₀ / r) ^ t`, with equality if and
only if `∀ i, x i = S₀ / r`. -/
theorem sum_powersetCard_prod_le_choose_mul_div_pow {r t : ℕ} (ht : 2 ≤ t) (htr : t ≤ r)
    {S₀ : ℝ} (hS₀ : 0 < S₀) {x : Fin r → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i)
    (hx_sum : ∑ i, x i = S₀) :
    (∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ i ∈ S, x i ≤
      (r.choose t : ℝ) * (S₀ / (r : ℝ)) ^ t) ∧
      (∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ i ∈ S, x i =
        (r.choose t : ℝ) * (S₀ / (r : ℝ)) ^ t ↔ ∀ i, x i = S₀ / (r : ℝ)) := by
  let f : (Fin r → ℝ) → ℝ := fun z ↦ ∑ S ∈ (univ : Finset (Fin r)).powersetCard t, ∏ i ∈ S, z i
  let K : Set (Fin r → ℝ) := Set.Icc 0 (fun _ ↦ S₀) ∩ {z | ∑ i, z i = S₀}
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let x₀ : Fin r → ℝ := fun _ ↦ S₀ / (r : ℝ)
  have hx_mem : x ∈ K := ⟨⟨hx_nonneg, fun i ↦
    hx_sum ▸ single_le_sum (fun j _ ↦ hx_nonneg j) (mem_univ i)⟩, hx_sum⟩
  have hx₀_mem : x₀ ∈ K := ⟨⟨fun _ ↦ div_nonneg hS₀.le hr_pos.le, fun _ ↦
    div_le_self hS₀.le (by exact_mod_cast (show 1 ≤ r by omega))⟩, by
      change ∑ _i : Fin r, S₀ / (r : ℝ) = S₀
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ S₀ hr_pos.ne']⟩
  have hK_compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum univ fun i _ ↦ continuous_apply i) continuous_const)
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun S _ ↦ continuous_finsetProd _ fun i _ ↦ continuous_apply i
  obtain ⟨xStar, hxStarK, hxStar_max⟩ :=
    hK_compact.exists_isMaxOn ⟨x₀, hx₀_mem⟩ hf_cont.continuousOn
  have hf_x₀ : f x₀ = (r.choose t : ℝ) * (S₀ / (r : ℝ)) ^ t := sum_powersetCard_prod_const _
  have hmax_const : ∀ z ∈ K, IsMaxOn f K z → ∀ i, z i = S₀ / (r : ℝ) := by
    intro z hzK hz_max
    have hz_pos : 0 < f z := (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos htr))
      (pow_pos (div_pos hS₀ hr_pos) t)).trans_le (hf_x₀.symm.trans_le (hz_max hx₀_mem))
    obtain ⟨S₁, hS₁_mem, hS₁_pos⟩ :
        ∃ S₁ ∈ (univ : Finset (Fin r)).powersetCard t, 0 < ∏ i ∈ S₁, z i := by
      by_contra! hall; linarith [sum_nonpos hall]
    have hzS₁_pos : ∀ k ∈ S₁, 0 < z k := fun k hk ↦ by
      by_contra! hle0; linarith [prod_eq_zero hk (le_antisymm hle0 (hzK.1.1 k))]
    have hconst_pair : ∀ i j : Fin r, z i = z j := by
      intro i j; by_contra hij_val
      have hij : i ≠ j := fun h ↦ hij_val (congrArg z h)
      let avg : ℝ := (z i + z j) / 2
      let y : Fin r → ℝ := fun k ↦ if k = i ∨ k = j then avg else z k
      let U : Finset (Fin r) := (univ.erase i).erase j
      have hjU : j ∉ U := notMem_erase j _
      have hi_mem : i ∉ insert j U := by
        rw [mem_insert, not_or]; exact ⟨hij, fun h ↦ notMem_erase i univ (erase_subset j _ h)⟩
      have huniv : (univ : Finset (Fin r)) = insert i (insert j U) := by
        rw [insert_erase (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), insert_erase (mem_univ i)]
      have hyU : ∑ k ∈ U, y k = ∑ k ∈ U, z k := sum_congr rfl fun k hk ↦ by
        simp [y, ne_of_mem_erase (erase_subset j _ hk), ne_of_mem_erase hk]
      have hy_sum : ∑ k, y k = S₀ := by
        have hsum_y : ∑ k, y k = y i + y j + ∑ k ∈ U, y k := by
          rw [huniv, sum_insert hi_mem, sum_insert hjU, add_assoc]
        have hsum_z : ∑ k, z k = z i + z j + ∑ k ∈ U, z k := by
          rw [huniv, sum_insert hi_mem, sum_insert hjU, add_assoc]
        rw [hsum_y, show y i = avg by simp [y], show y j = avg by simp [y], hyU, ← hzK.2, hsum_z]
        dsimp only [avg]; ring
      have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ by
        dsimp only [y]; split_ifs
        · exact div_nonneg (add_nonneg (hzK.1.1 i) (hzK.1.1 j)) zero_le_two
        · exact hzK.1.1 k
      have hyK : y ∈ K := ⟨⟨hy_nonneg, fun k ↦
        hy_sum ▸ single_le_sum (fun a _ ↦ hy_nonneg a) (mem_univ k)⟩, hy_sum⟩
      have hy_eq_on_U : ∀ d, ∑ S ∈ U.powersetCard d, ∏ a ∈ S, y a =
          ∑ S ∈ U.powersetCard d, ∏ a ∈ S, z a := fun d ↦
        sum_congr rfl fun S hS ↦ prod_congr rfl fun a ha ↦ by
          have haU : a ∈ U := (mem_powersetCard.mp hS).1 ha
          simp [y, ne_of_mem_erase (erase_subset j _ haU), ne_of_mem_erase haU]
      have hsplit_y := sum_powersetCard_prod_pair_split ht hij y
      have hsplit_z := sum_powersetCard_prod_pair_split ht hij z
      change f y = _ at hsplit_y; change f z = _ at hsplit_z
      rw [hy_eq_on_U t, hy_eq_on_U (t - 1), hy_eq_on_U (t - 2),
        show y i = avg by simp [y], show y j = avg by simp [y]] at hsplit_y
      have hdiff : f y - f z =
          ((z i - z j) / 2) ^ 2 * ∑ S ∈ U.powersetCard (t - 2), ∏ a ∈ S, z a := by
        rw [hsplit_y, hsplit_z]; dsimp only [avg]; ring
      have hC_pos : 0 < ∑ S ∈ U.powersetCard (t - 2), ∏ a ∈ S, z a := by
        have hsub_U : (S₁.erase i).erase j ⊆ U := fun a ha ↦ mem_erase.mpr
          ⟨ne_of_mem_erase ha, mem_erase.mpr ⟨ne_of_mem_erase (erase_subset j _ ha), mem_univ a⟩⟩
        obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq (by
          have := (mem_powersetCard.mp hS₁_mem).2
          have := Finset.pred_card_le_card_erase (s := S₁) (a := i)
          have := Finset.pred_card_le_card_erase (s := S₁.erase i) (a := j)
          omega : t - 2 ≤ #((S₁.erase i).erase j))
        exact lt_of_lt_of_le (Finset.prod_pos fun a ha ↦
            hzS₁_pos a (erase_subset i _ (erase_subset j _ (hT₀_sub ha))))
          (Finset.single_le_sum (f := fun S ↦ ∏ a ∈ S, z a)
            (fun S _ ↦ Finset.prod_nonneg fun a _ ↦ hzK.1.1 a)
            (mem_powersetCard.mpr ⟨hT₀_sub.trans hsub_U, hT₀_card⟩))
      have hsq_pos : 0 < ((z i - z j) / 2) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hij_val) two_ne_zero)
      exact not_le_of_gt (by linarith [mul_pos hsq_pos hC_pos] : f z < f y) (hz_max hyK)
    intro i
    have hsum_eq : ∑ j : Fin r, z j = (r : ℝ) * z i := by
      rw [sum_congr rfl fun j _ ↦ (hconst_pair i j).symm, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hzK.2] at hsum_eq; rw [eq_div_iff hr_pos.ne', mul_comm]; exact hsum_eq.symm
  have hxStar_eq : xStar = x₀ := funext (hmax_const xStar hxStarK hxStar_max)
  have hf_xStar : f xStar = (r.choose t : ℝ) * (S₀ / (r : ℝ)) ^ t := by rw [hxStar_eq, hf_x₀]
  exact ⟨(hxStar_max hx_mem).trans_eq hf_xStar,
    ⟨fun heq ↦ hmax_const x hx_mem fun z hzK ↦
      (hxStar_max hzK).trans_eq (hf_xStar.trans heq.symm),
     fun hall ↦ by change f x = _; rw [funext hall, hf_x₀]⟩⟩

end Papers.arxiv_2301_05678
