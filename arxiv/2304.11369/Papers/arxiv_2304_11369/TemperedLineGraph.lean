module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorota Kepa-Maksymowicz, Yuri Kozitsky,
   "Uniqueness of Markov random fields with higher-order dependencies", arXiv:2304.11369,
   https://arxiv.org/abs/2304.11369, DOI: https://doi.org/10.1214/23-aihp1423. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TemperedGrowth.Basic
public import PaperLib.Combinatorics.SimpleGraph.TemperedGrowth.SparseHubs
public import PaperLib.Probability.StatisticalMechanics.PreModification.Defs
public import Mathlib.Data.EReal.Basic

/-!
# Tempered Degree Growth, Path Oscillation Averages, and Hypergraph Line-Graph Bounds

This module formalizes Section 2 of Kępa-Maksymowicz–Kozitsky (`arXiv:2304.11369`):

1. **Section 2.1 — Path counting and sparse-hub temperedness**:
   - The logarithmic path-counting bound (`card_ballSimplePathsCard_le_of_log_tempered`).
   - The four-step intermediate supremum chain (`remark_G1rk_chain`) relating the cardinality of
     fixed-length ball-constrained simple paths to logarithmic and general degree averages over
     paths and animals.
   - The repaired sparse-hubs temperedness criterion (`isTempered_of_sparseHubs_repaired`).
2. **Section 2.2 — Path logarithmic-oscillation average and uniqueness condition**:
   - The `EReal`-valued path logarithmic-oscillation average (`pathLogOscAvg`), sending any path
     carrying an edge with `δ e ≤ 0` to `⊥` so that Mathlib's totalized `Real.log 0 = 0` cannot
     mask zero-oscillation factors.
   - Exact equivalence between the `EReal` average bound and the exponential product bound
     (`pathLogOscAvg_le_coe_iff_prod_le`, `prod_exp_two_mul_sub_one_le_of_pathLogOscAvg_le`),
     together with the global uniqueness hypothesis (`SatisfiesPathLogOscBound`).
3. **Section 2.3 — Explicit uniqueness criterion and separability / line-graph degree estimates**:
   - Elementary exponential inequalities (`exp_two_mul_sub_one_le_mul_exp`, `two_mul_le_exp`), the
     explicit oscillation bound (`pathLogOscAvg_le_of_le_kappa_mul`), and the universal-`κ`
     existential criterion (`prop_Gb1pn_exists_kappa`).
   - Hypergraph separability (`IsSeparable`), degree-one and edge-separation consequences
     (`IsSeparable.eq_singleton_of_degree_eq_one`, `IsSeparable.subsingleton_degree_eq_one`,
     `IsSeparable.degree_ne_one_of_two_le_ncard`, `IsSeparable.exists_separating_edges`),
     unconditional upper bounds on line-graph degrees (`lineGraph_degree_le_sum_degree_sub_one`,
     `lineGraph_degree_le_card_mul_sup_degree_sub_one`), the repaired linear lower bound
     (`card_sub_one_le_lineGraph_degree_of_isLinear`), the two-sided bounded-degree estimate
     (`two_sided_lineGraph_degree_bound`), and cardinality separation transferring to sparse hubs
     in the line graph (`hasSparseHubs_lineGraph_of_card_separation`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2304_11369`:
- `card_ballSimplePathsCard_le_of_log_tempered`
- `remark_G1rk_chain`
- `isTempered_of_sparseHubs_repaired`
- `pathLogOscAvg`, `pathLogOscAvg_def`, `pathLogOscAvg_eq_bot_of_exists_le_zero`,
  `pathLogOscAvg_eq_coe_of_forall_pos`, `pathLogOscAvg_le_coe_iff_prod_le`,
  `prod_exp_two_mul_sub_one_le_of_pathLogOscAvg_le`
- `SatisfiesPathLogOscBound`, `satisfiesPathLogOscBound_def`, `satisfiesPathLogOscBound_iff`
- `exp_two_mul_sub_one_le_mul_exp`, `two_mul_le_exp`, `pathLogOscAvg_le_of_le_kappa_mul`,
  `prop_Gb1pn_exists_kappa`
- `IsSeparable`, `isSeparable_def`, `isSeparable_iff`,
  `IsSeparable.eq_singleton_of_degree_eq_one`, `IsSeparable.subsingleton_degree_eq_one`,
  `IsSeparable.degree_ne_one_of_two_le_ncard`, `IsSeparable.exists_separating_edges`,
  `card_incEdgesSubFinset_eq_degree`, `lineGraph_degree_le_sum_degree_sub_one`,
  `lineGraph_degree_le_card_mul_sup_degree_sub_one`,
  `card_sub_one_le_lineGraph_degree_of_isLinear`, `two_sided_lineGraph_degree_bound`,
  `hasSparseHubs_lineGraph_of_card_separation`

## Source correspondence

In `main.tex` (Section 2):
- `\label{Ga1df}`: `SimpleGraph.IsTemperedSequence`, `SimpleGraph.IsTempered`.
- `\label{BBdf}`: `SimpleGraph.ballSimplePaths`, `SimpleGraph.ballSimplePathsCard`.
- `\label{Ga1pn}`, `\label{Ga5}`:
  `Papers.arxiv_2304_11369.card_ballSimplePathsCard_le_of_log_tempered`.
- `\label{Ga2pn}`, `\label{Ga7}`:
  `Papers.arxiv_2304_11369.isTempered_of_sparseHubs_repaired`.
- `\label{G1rk}`: `Papers.arxiv_2304_11369.remark_G1rk_chain`.
- `\label{Gb2a}`: `Papers.arxiv_2304_11369.pathLogOscAvg` and its evaluation/product API.
- `\label{Gb2b}`: `Papers.arxiv_2304_11369.SatisfiesPathLogOscBound`.
- `\label{Gb1pn}`, `\label{H}`: `Papers.arxiv_2304_11369.pathLogOscAvg_le_of_le_kappa_mul`,
  `Papers.arxiv_2304_11369.prop_Gb1pn_exists_kappa`.
- `\label{H1}`: `Papers.arxiv_2304_11369.exp_two_mul_sub_one_le_mul_exp`,
  `Papers.arxiv_2304_11369.two_mul_le_exp`.
- `\label{Gb3}`: `Papers.arxiv_2304_11369.IsSeparable` and consequences.
- `\label{Gb4}` (and `(Gb5)`, `(Gb4a)`):
  `Papers.arxiv_2304_11369.lineGraph_degree_le_sum_degree_sub_one`,
  `Papers.arxiv_2304_11369.lineGraph_degree_le_card_mul_sup_degree_sub_one`,
  `Papers.arxiv_2304_11369.card_sub_one_le_lineGraph_degree_of_isLinear`,
  `Papers.arxiv_2304_11369.two_sided_lineGraph_degree_bound`,
  `Papers.arxiv_2304_11369.hasSparseHubs_lineGraph_of_card_separation`.

## Formalization Notes

Three errata in Section 2 of `main.tex` are repaired here:

1. **Proposition `Ga2pn`**: The source states the temperedness constant as
   `2 * b̄`, omitting the low-degree threshold term `g (max n₀ (t 0))` contributed by vertices
   whose degree lies below `max n₀ (t 0)`. `isTempered_of_sparseHubs_repaired` includes this
   missing term.
2. **Proposition `Gb1pn`**: The source statement's literal quantifier order
   ("assume there exists `κ ∈ (0, 1)` such that `(H)` holds, then `(Gb2b)` holds") fails for
   `κ` close to `1`; the proof establishes the intended universal statement that for every
   `a, ε > 0` there exists `κ ∈ (0, 1)` (explicitly `κ = Real.exp (-(7 * a + ε))`) such that
   any hypergraph and oscillation family satisfying `(H)` with this `κ` satisfies `(Gb2b)`,
   formalized in `pathLogOscAvg_le_of_le_kappa_mul` and `prop_Gb1pn_exists_kappa`.
3. **Lower bound in `(Gb4)`**: The lower bound `|e| - 1 ≤ n_L(e)` does not
   follow from separability `(Gb3)` alone (for instance, a 6-vertex hyperedge `e` met by 4
   edges realizing all 6 two-element subsets of `{0, 1, 2, 3}` is separable while
   `|e| - 1 = 5 > 4 = n_L(e)`). Adding hypergraph linearity `H.IsLinear` repairs the bound,
   formalized in `card_sub_one_le_lineGraph_degree_of_isLinear`.
-/

@[expose] public section

open SimpleGraph Hypergraph ProbabilityTheory
open scoped Hypergraph

namespace Papers.arxiv_2304_11369

/-! ### Section 2.1: Path counting, intermediate chain, and repaired sparse hubs -/

section SectionTwoOne

variable {V : Type*}

private lemma sigma_cons_pair_inj {G : SimpleGraph V} [G.LocallyFinite] (u : V) :
    Function.Injective
      (fun wp : (Σ w : {w : V // w ∈ G.neighborFinset u}, Σ y : V, G.Walk w.1 y) ↦
        (⟨wp.2.1, Walk.cons ((G.mem_neighborFinset u wp.1.1).mp wp.1.2) wp.2.2⟩ :
          Σ y : V, G.Walk u y)) := by
  rintro ⟨⟨w₁, hw₁⟩, ⟨y₁, q₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨y₂, q₂⟩⟩ heq
  dsimp only at heq
  have hget : (Walk.cons ((G.mem_neighborFinset u w₁).mp hw₁) q₁).getVert 1 =
      (Walk.cons ((G.mem_neighborFinset u w₂).mp hw₂) q₂).getVert 1 :=
    congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.getVert 1) heq
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget
  subst hget
  have hy : y₁ = y₂ := congrArg Sigma.fst heq
  subst hy
  have hwalk := eq_of_heq (Sigma.ext_iff.mp heq).2
  obtain ⟨_, hq⟩ := Walk.cons.inj hwalk
  obtain rfl := eq_of_heq hq
  rfl

private noncomputable def walksOfLength (G : SimpleGraph V) [G.LocallyFinite] (u : V) :
    ℕ → Finset (Σ y : V, G.Walk u y)
  | 0 => {⟨u, Walk.nil⟩}
  | m + 1 =>
    ((G.neighborFinset u).attach.sigma fun w ↦ walksOfLength G w.1 m).map
      ⟨fun wp ↦ ⟨wp.2.1, Walk.cons ((G.mem_neighborFinset u wp.1.1).mp wp.1.2) wp.2.2⟩,
        sigma_cons_pair_inj u⟩

private lemma mem_walksOfLength (G : SimpleGraph V) [G.LocallyFinite] :
    ∀ (m : ℕ) (u : V) (p : Σ y : V, G.Walk u y),
      p ∈ walksOfLength G u m ↔ p.2.length = m
  | 0, u, ⟨y, q⟩ => by
    cases q with
    | nil => simp [walksOfLength]
    | @cons _ w _ hadj q' =>
      simp only [walksOfLength, Finset.mem_singleton, Walk.length_cons, Nat.add_one_ne_zero,
        iff_false]
      intro heq
      have hlen := congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.length) heq
      simp at hlen
  | m + 1, u, ⟨y, q⟩ => by
    simp only [walksOfLength, Finset.mem_map, Finset.mem_sigma, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Sigma.exists, Subtype.exists]
    constructor
    · rintro ⟨w, hw, y', q', hmem, heq⟩
      have hlen := congrArg (fun p : Σ y : V, G.Walk u y ↦ p.2.length) heq
      dsimp only at hlen
      rw [← hlen, Walk.length_cons, (mem_walksOfLength G m w ⟨y', q'⟩).mp hmem]
    · intro hlen
      cases q with
      | nil => simp at hlen
      | @cons _ w _ hadj q' =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨w, (G.mem_neighborFinset u w).mpr hadj, y, q',
          (mem_walksOfLength G m w ⟨y, q'⟩).mpr hlen, rfl⟩

private lemma sum_walksOfLength_inv_degree_le_one (G : SimpleGraph V) [G.LocallyFinite] :
    ∀ (m : ℕ) (u : V),
      ∑ p ∈ walksOfLength G u m, ∏ i : Fin m, (G.degree (p.2.getVert i) : ℝ)⁻¹ ≤ 1
  | 0, u => by simp [walksOfLength]
  | m + 1, u => by
    simp only [walksOfLength]
    rw [Finset.sum_map, Finset.sum_sigma]
    have hinner : ∀ w ∈ (G.neighborFinset u).attach,
        ∑ q ∈ walksOfLength G w.1 m,
          (∏ i : Fin (m + 1),
            (G.degree ((Walk.cons ((G.mem_neighborFinset u w.1).mp w.2) q.2).getVert i) : ℝ)⁻¹) ≤
          (G.degree u : ℝ)⁻¹ := by
      intro w _
      have hterm : ∀ q : Σ y : V, G.Walk w.1 y,
          (∏ i : Fin (m + 1),
            (G.degree ((Walk.cons ((G.mem_neighborFinset u w.1).mp w.2) q.2).getVert i) : ℝ)⁻¹) =
            (G.degree u : ℝ)⁻¹ * ∏ j : Fin m, (G.degree (q.2.getVert j) : ℝ)⁻¹ := by
        intro q
        rw [Fin.prod_univ_succ]
        congr 1
      simp_rw [hterm, ← Finset.mul_sum]
      calc (G.degree u : ℝ)⁻¹ *
            ∑ q ∈ walksOfLength G w.1 m, ∏ j : Fin m, (G.degree (q.2.getVert j) : ℝ)⁻¹
          ≤ (G.degree u : ℝ)⁻¹ * 1 := by
            gcongr
            exact sum_walksOfLength_inv_degree_le_one G m w.1
        _ = (G.degree u : ℝ)⁻¹ := mul_one _
    calc ∑ w ∈ (G.neighborFinset u).attach,
          ∑ q ∈ walksOfLength G w.1 m,
            ∏ i : Fin (m + 1),
              (G.degree ((Walk.cons ((G.mem_neighborFinset u w.1).mp w.2) q.2).getVert i) : ℝ)⁻¹
        ≤ ∑ _w ∈ (G.neighborFinset u).attach, (G.degree u : ℝ)⁻¹ :=
          Finset.sum_le_sum hinner
      _ = ((G.neighborFinset u).card : ℝ) * (G.degree u : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ := by
          rw [G.card_neighborFinset_eq_degree]
      _ ≤ 1 := by
          by_cases hd : G.degree u = 0
          · simp [hd]
          · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd)]

private lemma one_le_degree_of_mem_support {G : SimpleGraph V} [G.LocallyFinite]
    {u w : V} (p : G.Walk u w) (hp : 1 ≤ p.length) {v : V} (hv : v ∈ p.support) :
    1 ≤ G.degree v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hi_lt : i < p.length + 1 := p.length_support ▸ hi
  have hi' : i ≤ p.length := Nat.lt_succ_iff.mp hi_lt
  rw [← p.getVert_eq_support_getElem hi', ← G.card_neighborFinset_eq_degree]
  rcases eq_or_ne i 0 with rfl | hne
  · exact Finset.card_pos.mpr
      ⟨p.getVert 1, (G.mem_neighborFinset _ _).mpr (p.adj_getVert_succ hp)⟩
  · exact Finset.card_pos.mpr
      ⟨p.getVert (i - 1), (G.mem_neighborFinset _ _).mpr
        (p.adj_getVert_succ (i := i - 1) (by omega) |>.symm |> fun h ↦ by
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at h)⟩

private lemma sum_getVert_eq_sum_toFinset {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (f : V → ℝ) :
    ∑ i : Fin (p.length + 1), f (p.getVert i) =
      ∑ v ∈ (isAnimal_walk_support p).finite.toFinset, f v := by
  refine Finset.sum_bij (fun (i : Fin (p.length + 1)) _ ↦ p.getVert i) ?_ ?_ ?_ ?_
  · intro i _
    exact (isAnimal_walk_support p).finite.mem_toFinset.mpr (p.getVert_mem_support i)
  · intro i _ j _ hij
    rw [p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp i.2),
      p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp j.2)] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
  · intro v hv
    have hmem : v ∈ p.support := (isAnimal_walk_support p).finite.mem_toFinset.mp hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i < p.length + 1 := by rwa [← p.length_support]
    refine ⟨⟨i, hi'⟩, Finset.mem_univ _, ?_⟩
    exact p.getVert_eq_support_getElem (Nat.lt_succ_iff.mp hi')
  · intro _ _
    rfl

private lemma card_toFinset_ballSimplePathsCard_le_sup_log (G : SimpleGraph V) [G.LocallyFinite]
    {x : V} {r m : ℕ} (hm_pos : 1 ≤ m)
    (hΘ : ((G.finite_ballSimplePathsCard x r (m + 1)).toFinset).Nonempty) :
    let Θ := (G.finite_ballSimplePathsCard x r (m + 1)).toFinset
    (Θ.card : ℝ) ≤
      Θ.sup' hΘ (fun ϑ ↦
        Real.exp (((m + 1 : ℕ) : ℝ) *
          G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support})) := by
  intro Θ
  let f : (Σ y : V, G.Walk x y) → ℝ := fun ϑ ↦
    Real.exp (((m + 1 : ℕ) : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support})
  change (Θ.card : ℝ) ≤ Θ.sup' hΘ f
  set M_star : ℝ := Θ.sup' hΘ f
  have hfin := G.finite_ballSimplePathsCard x r (m + 1)
  have hM_star_pos : 0 < M_star := by
    obtain ⟨ϑ₀, hϑ₀⟩ := hΘ
    exact lt_of_lt_of_le (Real.exp_pos _) (Finset.le_sup' f hϑ₀)
  have hsub : Θ ⊆ walksOfLength G x m := fun ϑ hϑ ↦ by
    rw [mem_walksOfLength]
    have hlen : ϑ.2.length + 1 = m + 1 :=
      (mem_ballSimplePathsCard_iff.mp (hfin.mem_toFinset.mp hϑ)).2
    omega
  have hpath_bd : ∀ ϑ ∈ Θ,
      M_star⁻¹ ≤ ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
    intro ϑ hϑ
    have hmem := mem_ballSimplePathsCard_iff.mp (hfin.mem_toFinset.mp hϑ)
    have hpath : ϑ.2.IsPath := (mem_ballSimplePaths_iff.mp hmem.1).1
    have hlen : ϑ.2.length = m := by omega
    have hdeg : ∀ i : Fin (m + 1), 1 ≤ G.degree (ϑ.2.getVert i) := fun i ↦
      one_le_degree_of_mem_support ϑ.2 (hlen ▸ hm_pos) (ϑ.2.getVert_mem_support i)
    have hsum_eq :
        ∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support} := by
      calc ∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ)
          = ∑ i : Fin (ϑ.2.length + 1),
              Real.log (G.degree (ϑ.2.getVert (i : Fin (ϑ.2.length + 1))) : ℝ) := by
            refine Finset.sum_bij (fun (i : Fin (m + 1)) _ ↦ ⟨i.1, by omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a₁ _ a₂ _ hab ↦ by simpa [Fin.ext_iff] using hab)
              (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = ∑ v ∈ (isAnimal_walk_support ϑ.2).finite.toFinset, Real.log (G.degree v : ℝ) :=
            sum_getVert_eq_sum_toFinset hpath (fun v ↦ Real.log (G.degree v : ℝ))
        _ = ({v | v ∈ ϑ.2.support} : Set V).ncard *
              G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support} := by
            rw [animalAvg_eq_div_sum G (fun n ↦ Real.log n) (isAnimal_walk_support ϑ.2).finite,
              mul_div_cancel₀ _
                (Nat.cast_ne_zero.mpr (isAnimal_walk_support ϑ.2).pos_ncard.ne')]
        _ = ((m + 1 : ℕ) : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support} := by
            rw [ncard_support_of_isPath hpath, hlen]
    have hprod_pos : 0 < ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hdeg i)
    have hprod_le : ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ) ≤ M_star := by
      calc ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)
          = ∏ i : Fin (m + 1), Real.exp (Real.log (G.degree (ϑ.2.getVert i) : ℝ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact (Real.exp_log (Nat.cast_pos.mpr (hdeg i))).symm
        _ = Real.exp (∑ i : Fin (m + 1), Real.log (G.degree (ϑ.2.getVert i) : ℝ)) :=
            (Real.exp_sum _ _).symm
        _ = f ϑ := by simp only [f, hsum_eq]
        _ ≤ M_star := Finset.le_sup' f hϑ
    have hinv_le : M_star⁻¹ ≤ ∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
      simpa only [Finset.prod_inv_distrib] using inv_anti₀ hprod_pos hprod_le
    have hsplit : (∏ i : Fin (m + 1), (G.degree (ϑ.2.getVert i) : ℝ)⁻¹) ≤
        ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := by
      rw [Fin.prod_univ_castSucc]
      have hnonneg : 0 ≤ ∏ i : Fin m, (G.degree (ϑ.2.getVert (i : Fin m)) : ℝ)⁻¹ :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      have hlast_le : (G.degree (ϑ.2.getVert (Fin.last m)) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast hdeg (Fin.last m))
      calc (∏ i : Fin m, (G.degree (ϑ.2.getVert (i.castSucc : Fin (m + 1))) : ℝ)⁻¹) *
            (G.degree (ϑ.2.getVert (Fin.last m)) : ℝ)⁻¹
          ≤ (∏ i : Fin m, (G.degree (ϑ.2.getVert (i : Fin m)) : ℝ)⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left hlast_le hnonneg
        _ = ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ := mul_one _
    exact hinv_le.trans hsplit
  have hsum_le : (Θ.card : ℝ) * M_star⁻¹ ≤ 1 := by
    calc (Θ.card : ℝ) * M_star⁻¹
        = ∑ _ϑ ∈ Θ, M_star⁻¹ := by simp
      _ ≤ ∑ ϑ ∈ Θ, ∏ i : Fin m, (G.degree (ϑ.2.getVert i) : ℝ)⁻¹ :=
          Finset.sum_le_sum hpath_bd
      _ ≤ ∑ p ∈ walksOfLength G x m, ∏ i : Fin m, (G.degree (p.2.getVert i) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ by positivity
      _ ≤ 1 := sum_walksOfLength_inv_degree_le_one G m x
  calc (Θ.card : ℝ)
      = ((Θ.card : ℝ) * M_star⁻¹) * M_star := by
        rw [mul_assoc, inv_mul_cancel₀ hM_star_pos.ne', mul_one]
    _ ≤ 1 * M_star := mul_le_mul_of_nonneg_right hsum_le hM_star_pos.le
    _ = M_star := one_mul _

/-- Exponential counting bound for fixed-cardinality simple paths in metric balls of a
logarithmically tempered locally finite graph: if `N_seq` is `(fun n ↦ Real.log n, a)`-tempered
at `x`, then `|Θ_{N_seq k}^M(x)| ≤ Real.exp (a * M)` for all `k` and `M`. -/
theorem card_ballSimplePathsCard_le_of_log_tempered (G : SimpleGraph V) [G.LocallyFinite]
    {a : ℝ} {x : V} {N_seq : ℕ → ℕ}
    (hN : G.IsTemperedSequence (fun n : ℕ ↦ Real.log n) a x N_seq) (k M : ℕ) :
    ((G.ballSimplePathsCard x (N_seq k) M).ncard : ℝ) ≤ Real.exp (a * M) :=
  G.ncard_ballSimplePathsCard_le (fun _ _ ↦ le_rfl) hN k M

/-- Four-step intermediate supremum chain connecting the cardinality of `G.ballSimplePathsCard`
to the maximum exponential degree average over paths (first with `Real.log`, then with `g`), over
cardinality-`M` animals in `G.animalFamily`, and finally to `Real.exp (a * M)`. -/
theorem remark_G1rk_chain (G : SimpleGraph V) [G.LocallyFinite] {g : ℕ → ℝ} {a : ℝ}
    {x : V} {N_seq : ℕ → ℕ} (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : G.IsTemperedSequence g a x N_seq) {k M : ℕ}
    (hne : (G.ballSimplePathsCard x (N_seq k) M).Nonempty) :
    let Θ := (G.finite_ballSimplePathsCard x (N_seq k) M).toFinset
    let 𝒜M := (G.finite_animalFamily x (N_seq k)).toFinset.filter (fun A ↦ A.ncard = M)
    ∃ (hΘ : Θ.Nonempty) (h𝒜 : 𝒜M.Nonempty),
      (Θ.card : ℝ) ≤
        Θ.sup' hΘ (fun ϑ ↦
          Real.exp ((M : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support})) ∧
      Θ.sup' hΘ (fun ϑ ↦
          Real.exp ((M : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support})) ≤
        Θ.sup' hΘ (fun ϑ ↦ Real.exp ((M : ℝ) * G.animalAvg g {v | v ∈ ϑ.2.support})) ∧
      Θ.sup' hΘ (fun ϑ ↦ Real.exp ((M : ℝ) * G.animalAvg g {v | v ∈ ϑ.2.support})) ≤
        𝒜M.sup' h𝒜 (fun A ↦ Real.exp ((M : ℝ) * G.animalAvg g A)) ∧
      𝒜M.sup' h𝒜 (fun A ↦ Real.exp ((M : ℝ) * G.animalAvg g A)) ≤ Real.exp (a * M) := by
  intro Θ 𝒜M
  obtain ⟨_, hpos, havg⟩ := isTemperedSequence_iff.mp hN
  have hfinΘ := G.finite_ballSimplePathsCard x (N_seq k) M
  have hfin𝒜 := G.finite_animalFamily x (N_seq k)
  obtain ⟨ϑ₀, hϑ₀⟩ := hne
  have hϑ₀_mem := mem_ballSimplePathsCard_iff.mp hϑ₀
  have hϑ₀_ball := mem_ballSimplePaths_iff.mp hϑ₀_mem.1
  have hΘ : Θ.Nonempty := ⟨ϑ₀, hfinΘ.mem_toFinset.mpr hϑ₀⟩
  have h𝒜 : 𝒜M.Nonempty := by
    refine ⟨{v | v ∈ ϑ₀.2.support}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact hfin𝒜.mem_toFinset.mpr (G.support_mem_animalFamily_of_mem_ballSimplePaths hϑ₀_mem.1)
    · rw [ncard_support_of_isPath hϑ₀_ball.1, hϑ₀_mem.2]
  have hNk_pos : 0 < N_seq k := hpos k
  have hM_ge_two : 2 ≤ M := by
    have hlen : ϑ₀.2.length + 1 = M := hϑ₀_mem.2
    have hge : N_seq k ≤ ϑ₀.2.length := hϑ₀_ball.2.1
    omega
  refine ⟨hΘ, h𝒜, ?_, ?_, ?_, ?_⟩
  · cases M with
    | zero => omega
    | succ m =>
      exact card_toFinset_ballSimplePathsCard_le_sup_log G (by omega : 1 ≤ m) hΘ
  · refine Finset.sup'_le hΘ _ fun ϑ hϑ ↦ ?_
    have hmem := mem_ballSimplePathsCard_iff.mp (hfinΘ.mem_toFinset.mp hϑ)
    have hball := mem_ballSimplePaths_iff.mp hmem.1
    have hlen_pos : 1 ≤ ϑ.2.length := by
      have : N_seq k ≤ ϑ.2.length := hball.2.1
      omega
    have havg_le :
        G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support} ≤
          G.animalAvg g {v | v ∈ ϑ.2.support} :=
      G.animalAvg_le_animalAvg_of_forall fun v hv ↦
        hg _ (one_le_degree_of_mem_support ϑ.2 hlen_pos hv)
    have hexp_le :
        Real.exp ((M : ℝ) * G.animalAvg (fun n ↦ Real.log n) {v | v ∈ ϑ.2.support}) ≤
          Real.exp ((M : ℝ) * G.animalAvg g {v | v ∈ ϑ.2.support}) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg _))
    exact hexp_le.trans (Finset.le_sup' (f := fun ϑ ↦
      Real.exp ((M : ℝ) * G.animalAvg g {v | v ∈ ϑ.2.support})) hϑ)
  · refine Finset.sup'_le hΘ _ fun ϑ hϑ ↦ ?_
    have hmem := mem_ballSimplePathsCard_iff.mp (hfinΘ.mem_toFinset.mp hϑ)
    have hball := mem_ballSimplePaths_iff.mp hmem.1
    have hA_mem : {v | v ∈ ϑ.2.support} ∈ 𝒜M := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact hfin𝒜.mem_toFinset.mpr (G.support_mem_animalFamily_of_mem_ballSimplePaths hmem.1)
      · rw [ncard_support_of_isPath hball.1, hmem.2]
    exact Finset.le_sup' (f := fun A ↦ Real.exp ((M : ℝ) * G.animalAvg g A)) hA_mem
  · refine Finset.sup'_le h𝒜 _ fun A hA ↦ ?_
    have hA_fam : A ∈ G.animalFamily x (N_seq k) :=
      hfin𝒜.mem_toFinset.mp (Finset.mem_filter.mp hA).1
    have hle : G.animalAvg g A ≤ a := havg k A hA_fam
    exact Real.exp_le_exp.mpr (by
      rw [mul_comm a (M : ℝ)]
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- Repaired sparse-hubs temperedness criterion: if `G` has sparse hubs with separation function
`φ` and threshold `n₀`, `g` is monotone and nonnegative, `φ` is monotone and strictly positive,
`t` is strictly increasing, and `∑_{k=0}^∞ g (t (k + 1)) / φ (t k) = b`, then `G` is
`(g, g (max n₀ (t 0)) + 2 * b)`-tempered. -/
theorem isTempered_of_sparseHubs_repaired (G : SimpleGraph V) [G.LocallyFinite]
    {φ : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} {b : ℝ}
    (hG : G.HasSparseHubs φ n₀) (hg_mono : Monotone g) (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hφ_mono : Monotone φ) (hφ_pos : ∀ n : ℕ, 0 < φ n) (ht_mono : StrictMono t)
    (hb : HasSum (fun k : ℕ ↦ g (t (k + 1)) / φ (t k)) b) :
    G.IsTempered g (g (max n₀ (t 0)) + 2 * b) := by
  rw [← hb.tsum_eq]
  exact isTempered_of_hasSparseHubs_nonneg hG hg_mono hg_nonneg hφ_mono hφ_pos ht_mono hb.summable

end SectionTwoOne

/-! ### Sections 2.2 & 2.3 (Part 1): Path logarithmic-oscillation average and explicit criterion -/

section PathLogOscAvg

variable {V : Type*}

/-- Path logarithmic-oscillation average in `EReal` along a walk `ϑ` in `H.lineGraph`: equals `⊥`
whenever some edge `e` on `ϑ` satisfies `δ e ≤ 0` (guarding against `Real.log 0 = 0`), and
otherwise equals the real average `(∑ e ∈ A, Real.log (Real.exp (2 * δ e) - 1)) / A.card`
coerced to `EReal`, where `A` is the support finset of `ϑ`. -/
noncomputable def pathLogOscAvg (H : Hypergraph V) (δ : ↥E(H) → ℝ) {e₀ : ↥E(H)}
    (ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e) : EReal := by
  classical
  let A : Finset ↥E(H) := ϑ.2.support.toFinset
  exact if ∃ e ∈ A, δ e ≤ 0 then ⊥
    else (((∑ e ∈ A, Real.log (Real.exp (2 * δ e) - 1)) / (A.card : ℝ) : ℝ) : EReal)

/-- Definitional expansion of `pathLogOscAvg`. -/
lemma pathLogOscAvg_def (H : Hypergraph V) (δ : ↥E(H) → ℝ) {e₀ : ↥E(H)}
    (ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e) :
    pathLogOscAvg H δ ϑ = by
      classical
      let A : Finset ↥E(H) := ϑ.2.support.toFinset
      exact if ∃ e ∈ A, δ e ≤ 0 then ⊥
        else (((∑ e ∈ A, Real.log (Real.exp (2 * δ e) - 1)) / (A.card : ℝ) : ℝ) : EReal) :=
  rfl

/-- If some hyperedge in the support of `ϑ` has `δ e ≤ 0`, then `pathLogOscAvg H δ ϑ = ⊥`. -/
theorem pathLogOscAvg_eq_bot_of_exists_le_zero {H : Hypergraph V} {δ : ↥E(H) → ℝ}
    {e₀ : ↥E(H)} {ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e}
    (h : ∃ e ∈ ϑ.2.support, δ e ≤ 0) :
    pathLogOscAvg H δ ϑ = ⊥ := by
  classical
  rw [pathLogOscAvg_def]
  obtain ⟨e, he, hle⟩ := h
  refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨e, List.mem_toFinset.mpr he, hle⟩)

/-- If every hyperedge in the support of `ϑ` has strictly positive `δ e`, then `pathLogOscAvg`
equals the exact real average `(∑ e ∈ ϑ.2.support.toFinset, Real.log (Real.exp (2 * δ e) - 1)) /
ϑ.2.support.toFinset.card` coerced to `EReal`. -/
theorem pathLogOscAvg_eq_coe_of_forall_pos {H : Hypergraph V} [DecidableEq ↥E(H)]
    {δ : ↥E(H) → ℝ} {e₀ : ↥E(H)} {ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e}
    (h : ∀ e ∈ ϑ.2.support, 0 < δ e) :
    pathLogOscAvg H δ ϑ =
      (((∑ e ∈ ϑ.2.support.toFinset, Real.log (Real.exp (2 * δ e) - 1)) /
        (ϑ.2.support.toFinset.card : ℝ) : ℝ) : EReal) := by
  rw [pathLogOscAvg_def]
  dsimp only
  split_ifs with hex
  · obtain ⟨e, he, hle⟩ := hex
    simp only [List.mem_toFinset] at he
    exact False.elim ((not_le_of_gt (h e he)) hle)
  · congr 2
    · refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
    · exact congrArg (fun s : Finset ↥E(H) ↦ (s.card : ℝ)) (by ext e; simp)

/-- Equivalence between an upper bound on `pathLogOscAvg H δ ϑ` and the corresponding exponential
product bound over `ϑ.2.support.toFinset`, valid for any walk `ϑ` with nonnegative `δ` on its
support (including when some edge has `δ e = 0`). -/
theorem pathLogOscAvg_le_coe_iff_prod_le {H : Hypergraph V} [DecidableEq ↥E(H)]
    {δ : ↥E(H) → ℝ} {e₀ : ↥E(H)} {ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e} {c : ℝ}
    (hδ : ∀ e ∈ ϑ.2.support, 0 ≤ δ e) :
    pathLogOscAvg H δ ϑ ≤ (c : EReal) ↔
      ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) ≤
        Real.exp (c * (ϑ.2.support.toFinset.card : ℝ)) := by
  by_cases hex : ∃ e ∈ ϑ.2.support, δ e ≤ 0
  · obtain ⟨e, he, hle⟩ := hex
    have hzero : δ e = 0 := le_antisymm hle (hδ e he)
    have hprod_zero : ∏ e' ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e') - 1) = 0 :=
      Finset.prod_eq_zero (List.mem_toFinset.mpr he) (by simp [hzero])
    rw [pathLogOscAvg_eq_bot_of_exists_le_zero ⟨e, he, hle⟩, hprod_zero]
    exact ⟨fun _ ↦ (Real.exp_pos _).le, fun _ ↦ bot_le⟩
  · push Not at hex
    rw [pathLogOscAvg_eq_coe_of_forall_pos hex, EReal.coe_le_coe_iff]
    have hcard_pos : (0 : ℝ) < (ϑ.2.support.toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨e₀, List.mem_toFinset.mpr ϑ.2.start_mem_support⟩
    rw [div_le_iff₀ hcard_pos, ← Real.exp_le_exp, Real.exp_sum]
    have hprod_eq :
        ∏ e ∈ ϑ.2.support.toFinset, Real.exp (Real.log (Real.exp (2 * δ e) - 1)) =
          ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hpos : 0 < Real.exp (2 * δ e) - 1 := by
        have hlt : 1 < Real.exp (2 * δ e) :=
          Real.one_lt_exp_iff.mpr (by linarith [hex e (List.mem_toFinset.mp he)])
        linarith
      exact Real.exp_log hpos
    rw [hprod_eq]

/-- For a simple path `ϑ` with nonnegative `δ` on its support, an upper bound
`pathLogOscAvg H δ ϑ ≤ (c : EReal)` implies the product bound with exponent
`c * (ϑ.2.length + 1)`. -/
theorem prod_exp_two_mul_sub_one_le_of_pathLogOscAvg_le {H : Hypergraph V} [DecidableEq ↥E(H)]
    {δ : ↥E(H) → ℝ} {e₀ : ↥E(H)} {ϑ : Σ e : ↥E(H), H.lineGraph.Walk e₀ e} {c : ℝ}
    (hpath : ϑ.2.IsPath) (hδ : ∀ e ∈ ϑ.2.support, 0 ≤ δ e)
    (havg : pathLogOscAvg H δ ϑ ≤ (c : EReal)) :
    ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1) ≤
      Real.exp (c * ((ϑ.2.length + 1 : ℕ) : ℝ)) := by
  have hcard : ϑ.2.support.toFinset.card = ϑ.2.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, ϑ.2.length_support]
  simpa only [hcard] using (pathLogOscAvg_le_coe_iff_prod_le hδ).mp havg

/-- Global path logarithmic-oscillation uniqueness bound on `H.lineGraph`: for every hyperedge `e`,
scale index `k`, and simple path `ϑ ∈ H.lineGraph.ballSimplePaths e (N e k)`, the path
logarithmic-oscillation average is at most `-(a + ε)`. -/
def SatisfiesPathLogOscBound (H : Hypergraph V) (δ : ↥E(H) → ℝ)
    (N : ↥E(H) → ℕ → ℕ) (a ε : ℝ) : Prop :=
  ∀ (e : ↥E(H)) (k : ℕ) (ϑ : Σ f : ↥E(H), H.lineGraph.Walk e f),
    ϑ ∈ H.lineGraph.ballSimplePaths e (N e k) →
      pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal)

/-- Definitional expansion of `SatisfiesPathLogOscBound`. -/
lemma satisfiesPathLogOscBound_def (H : Hypergraph V) (δ : ↥E(H) → ℝ)
    (N : ↥E(H) → ℕ → ℕ) (a ε : ℝ) :
    SatisfiesPathLogOscBound H δ N a ε =
      (∀ (e : ↥E(H)) (k : ℕ) (ϑ : Σ f : ↥E(H), H.lineGraph.Walk e f),
        ϑ ∈ H.lineGraph.ballSimplePaths e (N e k) →
          pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal)) :=
  rfl

/-- Logical characterization of `SatisfiesPathLogOscBound`. -/
@[simp, grind =]
theorem satisfiesPathLogOscBound_iff {H : Hypergraph V} {δ : ↥E(H) → ℝ}
    {N : ↥E(H) → ℕ → ℕ} {a ε : ℝ} :
    SatisfiesPathLogOscBound H δ N a ε ↔
      ∀ (e : ↥E(H)) (k : ℕ) (ϑ : Σ f : ↥E(H), H.lineGraph.Walk e f),
        ϑ ∈ H.lineGraph.ballSimplePaths e (N e k) →
          pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal) :=
  Iff.rfl

end PathLogOscAvg

section ExplicitCriterion

/-- Elementary exponential bound `Real.exp (2 * δ) - 1 ≤ 2 * δ * Real.exp (2 * δ)` for all
`δ : ℝ`. -/
theorem exp_two_mul_sub_one_le_mul_exp (δ : ℝ) :
    Real.exp (2 * δ) - 1 ≤ 2 * δ * Real.exp (2 * δ) := by
  have h1 : -(2 * δ) + 1 ≤ Real.exp (-(2 * δ)) := Real.add_one_le_exp (-(2 * δ))
  have hpos : 0 < Real.exp (2 * δ) := Real.exp_pos _
  have hmul : (-(2 * δ) + 1) * Real.exp (2 * δ) ≤ Real.exp (-(2 * δ)) * Real.exp (2 * δ) :=
    mul_le_mul_of_nonneg_right h1 hpos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Elementary exponential bound `2 * B ≤ Real.exp B` for all `B : ℝ`. -/
theorem two_mul_le_exp (B : ℝ) : 2 * B ≤ Real.exp B := by
  by_cases hB : 0 ≤ B
  · have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hB1 : B ≤ Real.exp (B - 1) := by linarith [Real.add_one_le_exp (B - 1)]
    calc 2 * B ≤ Real.exp 1 * Real.exp (B - 1) :=
          mul_le_mul h2 hB1 hB (Real.exp_pos 1).le
      _ = Real.exp (1 + (B - 1)) := (Real.exp_add 1 (B - 1)).symm
      _ = Real.exp B := by ring_nf
  · linarith [Real.exp_pos B]

/-- Explicit path logarithmic-oscillation bound under a linear degree-controlled oscillation cap:
for `0 < a`, `0 < ε`, and `0 < κ ≤ Real.exp (-(7 * a + ε))`, if `g n ≥ Real.log n` for `n ≥ 1`,
`N` is `(g, a)`-tempered at `e₀` in `H.lineGraph`, and `0 ≤ δ e ≤ κ * (a + g (deg e))` for all
hyperedges `e`, then `pathLogOscAvg H δ ϑ ≤ -(a + ε)` for every `ϑ ∈ ballSimplePaths e₀ (N k)`. -/
theorem pathLogOscAvg_le_of_le_kappa_mul {V : Type*} {H : Hypergraph V} [H.lineGraph.LocallyFinite]
    {g : ℕ → ℝ} {δ : ↥E(H) → ℝ} {N : ℕ → ℕ} {e₀ : ↥E(H)} {a ε κ : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hκ_pos : 0 < κ) (hκ_le : κ ≤ Real.exp (-(7 * a + ε)))
    (hg : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n)
    (hN : H.lineGraph.IsTemperedSequence g a e₀ N)
    (hδ0 : ∀ e : ↥E(H), 0 ≤ δ e)
    (hδ : ∀ e : ↥E(H), δ e ≤ κ * (a + g (H.lineGraph.degree e)))
    (k : ℕ) {ϑ : Σ f : ↥E(H), H.lineGraph.Walk e₀ f}
    (hϑ : ϑ ∈ H.lineGraph.ballSimplePaths e₀ (N k)) :
    pathLogOscAvg H δ ϑ ≤ ((-(a + ε) : ℝ) : EReal) := by
  classical
  rw [pathLogOscAvg_le_coe_iff_prod_le (fun e _ ↦ hδ0 e)]
  obtain ⟨_, hN_pos, hN_avg⟩ := SimpleGraph.isTemperedSequence_iff.mp hN
  have hball := SimpleGraph.mem_ballSimplePaths_iff.mp hϑ
  have hlen_pos : 1 ≤ ϑ.2.length := (hN_pos k).trans_le hball.2.1
  have hκ_lt_one : κ < 1 :=
    lt_of_le_of_lt hκ_le (Real.exp_lt_one_iff.mpr (by linarith))
  have hlogκ_le : Real.log κ ≤ -(7 * a + ε) := by
    have hlog := Real.log_le_log hκ_pos hκ_le
    rwa [Real.log_exp] at hlog
  have hfac_nonneg : ∀ e ∈ ϑ.2.support.toFinset, 0 ≤ Real.exp (2 * δ e) - 1 := fun e _ ↦ by
    have : (1 : ℝ) ≤ Real.exp (2 * δ e) := Real.one_le_exp (by linarith [hδ0 e])
    linarith
  have hfac_le : ∀ e ∈ ϑ.2.support.toFinset,
      Real.exp (2 * δ e) - 1 ≤
        Real.exp (Real.log κ + 3 * (a + g (H.lineGraph.degree e))) := by
    intro e he
    set B : ℝ := a + g (H.lineGraph.degree e)
    have hdeg_pos : 1 ≤ H.lineGraph.degree e :=
      one_le_degree_of_mem_support ϑ.2 hlen_pos (List.mem_toFinset.mp he)
    have hg_nonneg : 0 ≤ g (H.lineGraph.degree e) := by
      have h1 : (1 : ℝ) ≤ (H.lineGraph.degree e : ℝ) := by exact_mod_cast hdeg_pos
      have hlog0 : 0 ≤ Real.log (H.lineGraph.degree e : ℝ) := Real.log_nonneg h1
      exact hlog0.trans (hg _ hdeg_pos)
    have hB_nonneg : 0 ≤ B := by linarith
    have h2δ_le : 2 * δ e ≤ 2 * (κ * B) := by linarith [hδ e]
    calc Real.exp (2 * δ e) - 1
        ≤ 2 * δ e * Real.exp (2 * δ e) := exp_two_mul_sub_one_le_mul_exp (δ e)
      _ ≤ 2 * (κ * B) * Real.exp (2 * (κ * B)) := by
          exact mul_le_mul h2δ_le (Real.exp_le_exp.mpr h2δ_le)
            (Real.exp_pos _).le (by positivity)
      _ = κ * (2 * B) * Real.exp (2 * κ * B) := by rw [← mul_assoc 2 κ B]; ring
      _ ≤ κ * Real.exp B * Real.exp (2 * κ * B) := by
          gcongr
          exact two_mul_le_exp B
      _ = Real.exp (Real.log κ) * Real.exp B * Real.exp (2 * κ * B) := by
          rw [Real.exp_log hκ_pos]
      _ = Real.exp (Real.log κ + (2 * κ + 1) * B) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (Real.log κ + 3 * B) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have hfin_supp : ({e | e ∈ ϑ.2.support} : Set ↥E(H)).Finite :=
    (SimpleGraph.isAnimal_walk_support ϑ.2).finite
  have htoFinset_eq : ϑ.2.support.toFinset = hfin_supp.toFinset := by
    ext e
    simp [hfin_supp.mem_toFinset]
  have hcard_eq : (ϑ.2.support.toFinset.card : ℝ) =
      (({e | e ∈ ϑ.2.support} : Set ↥E(H)).ncard : ℝ) := by
    rw [htoFinset_eq, ← Set.ncard_coe_finset, hfin_supp.coe_toFinset]
  have havg_le : H.lineGraph.animalAvg g {e | e ∈ ϑ.2.support} ≤ a :=
    hN_avg k _ (H.lineGraph.support_mem_animalFamily_of_mem_ballSimplePaths hϑ)
  have hsum_g :
      ∑ e ∈ ϑ.2.support.toFinset, g (H.lineGraph.degree e) ≤
        a * (ϑ.2.support.toFinset.card : ℝ) := by
    rw [hcard_eq, htoFinset_eq]
    have hpos_ncard : (0 : ℝ) < (({e | e ∈ ϑ.2.support} : Set ↥E(H)).ncard : ℝ) :=
      Nat.cast_pos.mpr (SimpleGraph.isAnimal_walk_support ϑ.2).pos_ncard
    rw [H.lineGraph.animalAvg_eq_div_sum g hfin_supp, div_le_iff₀ hpos_ncard] at havg_le
    exact havg_le
  calc ∏ e ∈ ϑ.2.support.toFinset, (Real.exp (2 * δ e) - 1)
      ≤ ∏ e ∈ ϑ.2.support.toFinset,
          Real.exp (Real.log κ + 3 * (a + g (H.lineGraph.degree e))) :=
        Finset.prod_le_prod₀ hfac_nonneg hfac_le
    _ = Real.exp (∑ e ∈ ϑ.2.support.toFinset,
          (Real.log κ + 3 * (a + g (H.lineGraph.degree e)))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (-(a + ε) * (ϑ.2.support.toFinset.card : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsum_eq :
            ∑ e ∈ ϑ.2.support.toFinset,
              (Real.log κ + 3 * (a + g (H.lineGraph.degree e))) =
              (Real.log κ + 3 * a) * (ϑ.2.support.toFinset.card : ℝ) +
                3 * ∑ e ∈ ϑ.2.support.toFinset, g (H.lineGraph.degree e) := by
          have hrew : ∀ e ∈ ϑ.2.support.toFinset,
              Real.log κ + 3 * (a + g (H.lineGraph.degree e)) =
                (Real.log κ + 3 * a) + 3 * g (H.lineGraph.degree e) := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_comm (ϑ.2.support.toFinset.card : ℝ), ← Finset.mul_sum]
        rw [hsum_eq]
        have hcard_nonneg : (0 : ℝ) ≤ (ϑ.2.support.toFinset.card : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Universal-`κ` explicit uniqueness criterion: for any `a > 0` and `ε > 0`, there exists
`κ ∈ (0, 1)` (explicitly `Real.exp (-(7 * a + ε))`) such that every locally finite hypergraph
line graph tempered with `(g, a)` (where `g n ≥ Real.log n` for `n ≥ 1`) and every nonnegative
oscillation family `δ` satisfying `δ e ≤ κ * (a + g (H.lineGraph.degree e))` satisfies
`SatisfiesPathLogOscBound H δ N a ε`. -/
theorem prop_Gb1pn_exists_kappa.{u} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {V : Type u} {H : Hypergraph V} [H.lineGraph.LocallyFinite]
        {g : ℕ → ℝ} {δ : ↥E(H) → ℝ} {N : ↥E(H) → ℕ → ℕ},
        (∀ n : ℕ, 1 ≤ n → Real.log n ≤ g n) →
        (∀ e : ↥E(H), H.lineGraph.IsTemperedSequence g a e (N e)) →
        (∀ e : ↥E(H), 0 ≤ δ e) →
        (∀ e : ↥E(H), δ e ≤ κ * (a + g (H.lineGraph.degree e))) →
        SatisfiesPathLogOscBound H δ N a ε := by
  refine ⟨Real.exp (-(7 * a + ε)), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
  intro V H _ g δ N hg hN hδ0 hδ e k ϑ hϑ
  exact pathLogOscAvg_le_of_le_kappa_mul ha hε (Real.exp_pos _) le_rfl hg (hN e) hδ0 hδ k hϑ

end ExplicitCriterion

/-! ### Section 2.3 (Part 2): Hypergraph separability and line-graph degree estimates -/

section SeparabilityAndLineGraph

variable {V : Type*}

/-- A hypergraph `H` is **separable** if every vertex `x` is uniquely determined as the
intersection of all hyperedges incident to `x`: `⋂ e ∈ H.incEdges x, e = {x}`. -/
def IsSeparable (H : Hypergraph V) : Prop :=
  ∀ x : V, ⋂ e ∈ H.incEdges x, e = {x}

/-- Definitional expansion of `IsSeparable`. -/
lemma isSeparable_def (H : Hypergraph V) :
    IsSeparable H = (∀ x : V, ⋂ e ∈ H.incEdges x, e = {x}) :=
  rfl

/-- Logical characterization of `IsSeparable`. -/
@[simp, grind =]
theorem isSeparable_iff {H : Hypergraph V} :
    IsSeparable H ↔ ∀ x : V, ⋂ e ∈ H.incEdges x, e = {x} :=
  Iff.rfl

/-- In a separable hypergraph, if a vertex `x ∈ e` of a hyperedge `e ∈ E(H)` has degree `1`,
then `e` must be the singleton `{x}`. -/
theorem IsSeparable.eq_singleton_of_degree_eq_one {H : Hypergraph V} (hsep : IsSeparable H)
    {e : Set V} (he : e ∈ E(H)) {x : V} (hx : x ∈ e) (hdeg : H.degree x = 1) :
    e = {x} := by
  rw [degree_def] at hdeg
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp hdeg
  have hinc : e ∈ H.incEdges x := mem_incEdges_iff.mpr ⟨he, hx⟩
  rw [hf, Set.mem_singleton_iff] at hinc
  subst hinc
  have hcap := isSeparable_iff.mp hsep x
  rw [hf] at hcap
  simpa using hcap

/-- In a separable hypergraph, every hyperedge `e ∈ E(H)` contains at most one vertex of
degree `1`. -/
theorem IsSeparable.subsingleton_degree_eq_one {H : Hypergraph V} (hsep : IsSeparable H)
    {e : Set V} (he : e ∈ E(H)) :
    {x ∈ e | H.degree x = 1}.Subsingleton := by
  rintro x ⟨hx, hdx⟩ y ⟨hy, hdy⟩
  have h1 : e = {x} := IsSeparable.eq_singleton_of_degree_eq_one hsep he hx hdx
  have h2 : e = {y} := IsSeparable.eq_singleton_of_degree_eq_one hsep he hy hdy
  exact Set.singleton_injective (h1.symm.trans h2)

/-- In a separable hypergraph, no vertex of a hyperedge `e ∈ E(H)` with `2 ≤ e.ncard` has
degree `1`. -/
theorem IsSeparable.degree_ne_one_of_two_le_ncard {H : Hypergraph V} (hsep : IsSeparable H)
    {e : Set V} (he : e ∈ E(H)) (hcard : 2 ≤ e.ncard) {x : V} (hx : x ∈ e) :
    H.degree x ≠ 1 := by
  intro hdeg
  have heq : e = {x} := IsSeparable.eq_singleton_of_degree_eq_one hsep he hx hdeg
  rw [heq, Set.ncard_singleton] at hcard
  omega

/-- In a separable hypergraph, any two distinct vertices `x ≠ y` are separated in both directions
by hyperedges of `H`. (In particular, for any hyperedge `e` containing both `x` and `y`, both
separating hyperedges are distinct from `e`.) -/
theorem IsSeparable.exists_separating_edges {H : Hypergraph V} (hsep : IsSeparable H)
    {x y : V} (hne : x ≠ y) :
    (∃ e₁ ∈ E(H), x ∈ e₁ ∧ y ∉ e₁) ∧ (∃ e₂ ∈ E(H), y ∈ e₂ ∧ x ∉ e₂) := by
  have aux : ∀ {u v : V}, u ≠ v → ∃ e ∈ E(H), u ∈ e ∧ v ∉ e := by
    intro u v huv
    have hnot : v ∉ ⋂ e ∈ H.incEdges u, e := by
      rw [isSeparable_iff.mp hsep u, Set.mem_singleton_iff]
      exact huv.symm
    rw [Set.mem_iInter₂] at hnot
    push Not at hnot
    obtain ⟨e, he, hv⟩ := hnot
    exact ⟨e, (mem_incEdges_iff.mp he).1, (mem_incEdges_iff.mp he).2, hv⟩
  exact ⟨aux hne, aux hne.symm⟩

/-- For a locally finite hypergraph `H`, the cardinality of `H.incEdgesSubFinset hH x` equals
`H.degree x`. -/
theorem card_incEdgesSubFinset_eq_degree (H : Hypergraph V) (hH : H.IsLocallyFinite) (x : V) :
    (H.incEdgesSubFinset hH x).card = H.degree x := by
  rw [degree_def]
  have himg : Subtype.val '' (H.incEdgesSubFinset hH x : Set ↥E(H)) = H.incEdges x := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, mem_incEdgesSubFinset_iff, mem_incEdges_iff]
    exact ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ ⟨f.2, hf⟩, fun ⟨he, hxe⟩ ↦ ⟨⟨e, he⟩, hxe, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- First upper bound on the degree of a hyperedge `e` in `H.lineGraph`: unconditionally for any
locally finite hypergraph with finite edges, `H.lineGraph.degree e ≤ ∑ x ∈ e, (H.degree x - 1)`. -/
theorem lineGraph_degree_le_sum_degree_sub_one (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite] (e : ↥E(H)) :
    H.lineGraph.degree e ≤ ∑ x ∈ H.edgeVertexFinset hfin e, (H.degree x - 1) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : H.lineGraph.neighborFinset e ⊆
      (H.edgeVertexFinset hfin e).biUnion fun x ↦ (H.incEdgesSubFinset hH x).erase e := by
    intro f hf
    have hadj := lineGraph_adj.mp ((H.lineGraph.mem_neighborFinset e f).mp hf)
    obtain ⟨x, hxe, hxf⟩ := hadj.2
    exact Finset.mem_biUnion.mpr ⟨x, H.mem_edgeVertexFinset_iff.mpr hxe,
      Finset.mem_erase.mpr ⟨hadj.1.symm, H.mem_incEdgesSubFinset_iff.mpr hxf⟩⟩
  calc (H.lineGraph.neighborFinset e).card
      ≤ ((H.edgeVertexFinset hfin e).biUnion fun x ↦ (H.incEdgesSubFinset hH x).erase e).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ H.edgeVertexFinset hfin e, ((H.incEdgesSubFinset hH x).erase e).card :=
        Finset.card_biUnion_le
    _ = ∑ x ∈ H.edgeVertexFinset hfin e, (H.degree x - 1) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxe : e ∈ H.incEdgesSubFinset hH x :=
          H.mem_incEdgesSubFinset_iff.mpr (H.mem_edgeVertexFinset_iff.mp hx)
        rw [Finset.card_erase_of_mem hxe, card_incEdgesSubFinset_eq_degree H hH x]

/-- Second upper bound on the degree of a hyperedge `e` in `H.lineGraph`:
`H.lineGraph.degree e ≤ |e| * sup_{x ∈ e} (H.degree x - 1)`. -/
theorem lineGraph_degree_le_card_mul_sup_degree_sub_one (H : Hypergraph V)
    (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite]
    (e : ↥E(H)) :
    H.lineGraph.degree e ≤
      (H.edgeVertexFinset hfin e).card *
        (H.edgeVertexFinset hfin e).sup (fun x ↦ H.degree x - 1) := by
  calc H.lineGraph.degree e
      ≤ ∑ x ∈ H.edgeVertexFinset hfin e, (H.degree x - 1) :=
        lineGraph_degree_le_sum_degree_sub_one H hH hfin e
    _ ≤ ∑ _x ∈ H.edgeVertexFinset hfin e,
          (H.edgeVertexFinset hfin e).sup (fun x ↦ H.degree x - 1) :=
        Finset.sum_le_sum fun x hx ↦ Finset.le_sup (f := fun x ↦ H.degree x - 1) hx
    _ = (H.edgeVertexFinset hfin e).card *
          (H.edgeVertexFinset hfin e).sup (fun x ↦ H.degree x - 1) := by
        simp

/-- Repaired lower bound on the line-graph degree of a hyperedge `e`: in a locally finite,
finite-edge, linear hypergraph, if `e` contains at most one vertex of degree `1`, then
`|e| - 1 ≤ H.lineGraph.degree e`. -/
theorem card_sub_one_le_lineGraph_degree_of_isLinear (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite] (hlin : H.IsLinear) {e : ↥E(H)}
    (hsub : {x ∈ e.1 | H.degree x = 1}.Subsingleton) :
    (H.edgeVertexFinset hfin e).card - 1 ≤ H.lineGraph.degree e := by
  classical
  set S : Finset V := (H.edgeVertexFinset hfin e).filter fun x ↦ 2 ≤ H.degree x
  set T : Finset V := (H.edgeVertexFinset hfin e).filter fun x ↦ ¬ (2 ≤ H.degree x)
  have hT_card : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    have hmem : ∀ z ∈ T, z ∈ {v ∈ e.1 | H.degree v = 1} := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hze : z ∈ e.1 := H.mem_edgeVertexFinset_iff.mp hz'.1
      have hge1 : 1 ≤ H.degree z := by
        rw [← card_incEdgesSubFinset_eq_degree H hH z]
        exact Finset.card_pos.mpr ⟨e, H.mem_incEdgesSubFinset_iff.mpr hze⟩
      exact ⟨hze, by omega⟩
    exact hsub (hmem x hx) (hmem y hy)
  have hcard_split : S.card + T.card = (H.edgeVertexFinset hfin e).card :=
    Finset.card_filter_add_card_filter_not (s := H.edgeVertexFinset hfin e)
      (p := fun x ↦ 2 ≤ H.degree x)
  have hex : ∀ x : {z : V // z ∈ S}, ∃ f : ↥E(H), f ≠ e ∧ x.1 ∈ f.1 := by
    intro x
    have hxS := Finset.mem_filter.mp x.2
    have hxe : e ∈ H.incEdgesSubFinset hH x.1 :=
      H.mem_incEdgesSubFinset_iff.mpr (H.mem_edgeVertexFinset_iff.mp hxS.1)
    have hpos : 0 < ((H.incEdgesSubFinset hH x.1).erase e).card := by
      rw [Finset.card_erase_of_mem hxe, card_incEdgesSubFinset_eq_degree H hH x.1]
      omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f, (Finset.mem_erase.mp hf).1, H.mem_incEdgesSubFinset_iff.mp (Finset.mem_erase.mp hf).2⟩
  let φ : {z : V // z ∈ S} → ↥E(H) := fun x ↦ Classical.choose (hex x)
  have hφ_spec : ∀ x : {z : V // z ∈ S}, φ x ≠ e ∧ x.1 ∈ (φ x).1 :=
    fun x ↦ Classical.choose_spec (hex x)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hne_val : (e : Set V) ≠ ((φ x : ↥E(H)) : Set V) :=
      Subtype.coe_ne_coe.mpr (hφ_spec x).1.symm
    have hx_inter : x.1 ∈ (e : Set V) ∩ ((φ x : ↥E(H)) : Set V) :=
      ⟨H.mem_edgeVertexFinset_iff.mp (Finset.mem_filter.mp x.2).1, (hφ_spec x).2⟩
    have hy_inter : y.1 ∈ (e : Set V) ∩ ((φ x : ↥E(H)) : Set V) :=
      ⟨H.mem_edgeVertexFinset_iff.mp (Finset.mem_filter.mp y.2).1, hxy ▸ (hφ_spec y).2⟩
    exact Subtype.ext (hlin.inter_subsingleton e.2 (φ x).2 hne_val hx_inter hy_inter)
  have hφ_sub : S.attach.image φ ⊆ H.lineGraph.neighborFinset e := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hf
    refine (H.lineGraph.mem_neighborFinset e (φ x)).mpr (lineGraph_adj.mpr ⟨(hφ_spec x).1.symm, ?_⟩)
    exact ⟨x.1, H.mem_edgeVertexFinset_iff.mp (Finset.mem_filter.mp x.2).1, (hφ_spec x).2⟩
  have hS_le : S.card ≤ H.lineGraph.degree e := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc S.card = S.attach.card := (Finset.card_attach).symm
      _ = (S.attach.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (H.lineGraph.neighborFinset e).card := Finset.card_le_card hφ_sub
  omega

/-- Two-sided line-graph degree estimate for a locally finite, finite-edge, linear, separable
hypergraph whose vertex degrees are bounded by `d_max`:
`|e| - 1 ≤ H.lineGraph.degree e ≤ |e| * (d_max - 1)`. -/
theorem two_sided_lineGraph_degree_bound (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite] (hlin : H.IsLinear)
    (hsep : IsSeparable H) {d_max : ℕ} (hdeg : ∀ x : V, H.degree x ≤ d_max) (e : ↥E(H)) :
    (H.edgeVertexFinset hfin e).card - 1 ≤ H.lineGraph.degree e ∧
      H.lineGraph.degree e ≤ (H.edgeVertexFinset hfin e).card * (d_max - 1) := by
  refine ⟨card_sub_one_le_lineGraph_degree_of_isLinear H hH hfin hlin
    (IsSeparable.subsingleton_degree_eq_one hsep e.2), ?_⟩
  have hsup : (H.edgeVertexFinset hfin e).sup (fun x ↦ H.degree x - 1) ≤ d_max - 1 :=
    Finset.sup_le fun x _ ↦ Nat.sub_le_sub_right (hdeg x) 1
  exact (lineGraph_degree_le_card_mul_sup_degree_sub_one H hH hfin e).trans
    (Nat.mul_le_mul_left _ hsup)

/-- Transfer of hyperedge-cardinality distance separation to sparse hubs in `H.lineGraph`:
if every vertex has degree at most `d_max` with `2 ≤ d_max`, `φ` is monotone, `m₀ * (d_max - 1)
≤ n₀`, and distinct hyperedges `e, e'` with `min |e| |e'| ≥ m₀` are separated in `H.lineGraph`
by at least `φ (min |e| |e'|)`, then `H.lineGraph` has sparse hubs with function
`fun n ↦ φ (n / (d_max - 1))` and threshold `n₀`. -/
theorem hasSparseHubs_lineGraph_of_card_separation (H : Hypergraph V) (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) [H.lineGraph.LocallyFinite] {d_max m₀ n₀ : ℕ} {φ : ℕ → ℝ}
    (hd : 2 ≤ d_max) (hdeg : ∀ x : V, H.degree x ≤ d_max) (hφ_mono : Monotone φ)
    (hm₀ : m₀ * (d_max - 1) ≤ n₀)
    (hdist : ∀ e e' : ↥E(H), e ≠ e' →
      m₀ ≤ min (H.edgeVertexFinset hfin e).card (H.edgeVertexFinset hfin e').card →
      ∀ p : H.lineGraph.Walk e e',
        φ (min (H.edgeVertexFinset hfin e).card (H.edgeVertexFinset hfin e').card) ≤
          (p.length : ℝ)) :
    H.lineGraph.HasSparseHubs (fun n ↦ φ (n / (d_max - 1))) n₀ := by
  rw [SimpleGraph.hasSparseHubs_iff]
  intro e e' hne hmin p
  have hub : ∀ f : ↥E(H),
      H.lineGraph.degree f ≤ (H.edgeVertexFinset hfin f).card * (d_max - 1) := by
    intro f
    have hsup : (H.edgeVertexFinset hfin f).sup (fun x ↦ H.degree x - 1) ≤ d_max - 1 :=
      Finset.sup_le fun x _ ↦ Nat.sub_le_sub_right (hdeg x) 1
    exact (lineGraph_degree_le_card_mul_sup_degree_sub_one H hH hfin f).trans
      (Nat.mul_le_mul_left _ hsup)
  have hmin_le :
      min (H.lineGraph.degree e) (H.lineGraph.degree e') ≤
        min (H.edgeVertexFinset hfin e).card (H.edgeVertexFinset hfin e').card *
          (d_max - 1) := by
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact min_le_min (hub e) (hub e')
  have hd_pos : 0 < d_max - 1 := by omega
  have hm₀_le : m₀ ≤ min (H.edgeVertexFinset hfin e).card (H.edgeVertexFinset hfin e').card :=
    Nat.le_of_mul_le_mul_right ((hm₀.trans hmin).trans hmin_le) hd_pos
  have hdiv_le :
      min (H.lineGraph.degree e) (H.lineGraph.degree e') / (d_max - 1) ≤
        min (H.edgeVertexFinset hfin e).card (H.edgeVertexFinset hfin e').card :=
    Nat.div_le_of_le_mul (by rwa [mul_comm])
  exact (hφ_mono hdiv_le).trans (hdist e e' hne hm₀_le p)

end SeparabilityAndLineGraph

end Papers.arxiv_2304_11369
