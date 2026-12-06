module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15367.BernoulliDomination
public import Papers.arxiv_2303_15367.CouponCollector
public import Papers.arxiv_2303_15367.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Short-List Bernoulli-Domination, List Concentration, and Local Recolouring

This module formalizes Section 3.2 (`cor:ind_set_corr`, `lem:MOL-list-conc`, `cor:exp-list-conc`)
and Section 2.1.2 / Section 3.3 (`thm:recol`) of Hurley and Pirot, *Uniformly Random Colourings of
Sparse Graphs* (`arXiv:2303.15367v1`), under standard Lean axioms.

## Main declarations

- `card_kColoringSet_ge_mul_pow_delete_indepSet`,
  `ind_set_short_lists_bernoulliDominated_of_card_ge`,
  `ind_set_short_lists_bernoulliDominated`: Bernoulli-domination of short available colour lists on
  independent sets (`cor:ind_set_corr`).
- `piFinset_color_used_neg_corr`, `piFinset_unused_colors_chernoff_lower`,
  `extensionsToDelete`, `mol_list_conc_delete`: resampling-coupling negative correlation and
  Molloy's lower-tail concentration lemma for extensions of a partial colouring of `G \ N[v]` to
  `G \ {v}` (`lem:MOL-list-conc`).
- `exp_list_conc`, `exp_list_conc_lt`, `prob_availCountK_le_of_delete_card_ge`,
  `exp_list_conc_full_graph_half`: exponential lower-tail concentration for `ℓ_σ(v)` on `G \ {v}`
  and its size-biased full-graph consequence (`cor:exp-list-conc`).
- `isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two`,
  `triangle_free_loose_and_thawed`: deterministic local recolouring and Theorem 2.7 (`thm:recol`)
  establishing `(Δ + 1)`-looseness and `1`-thawedness in triangle-free graphs.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`):
- Section 3.2 (`cor:ind_set_corr`, L718-736): `card_kColoringSet_ge_mul_pow_delete_indepSet`,
  `ind_set_short_lists_bernoulliDominated_of_card_ge`, `ind_set_short_lists_bernoulliDominated`.
- Section 3.2 & Appendix (`lem:MOL-list-conc`, L741-749, L1329-1375):
  `piFinset_color_used_neg_corr`, `piFinset_unused_colors_chernoff_lower`, `mol_list_conc_delete`.
- Section 3.2 (`cor:exp-list-conc`, L753-774): `exp_list_conc`, `exp_list_conc_lt`.
- Section 2.1.2 & Section 3.3 (`thm:recol`, L411-422, L852-864):
  `isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two`, `triangle_free_loose_and_thawed`.

## Formalization notes

In Lemma 3.7 (`lem:MOL-list-conc`, L741-749 and L1329-1337), the statement asks for the uniformly
random extension of `σ₀` (a colouring of `G \ N[v]`) to `G`, whereas the resampling proof
(L1365-1375) and the sole application in Corollary 3.8 (L769-771) are for extensions to `G \ {v}`
(where neighbours of `v` are coloured independently from `L_{σ₀}(u)` without weighting by
`ℓ_σ(v)`). Accordingly, `mol_list_conc_delete` is formalized for uniformly random extensions of
`σ₀` to `G \ {v}`. In Corollary 3.8 (L765), the repaired linear-regime threshold `7 t Δ / ℓ` from
Theorem 3.3 replaces `6 t Δ / ℓ` while preserving the exact conclusion `2 exp (-δ^2 ℓ / 2)`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Private Graph-Isomorphism and Analytic Helpers -/

section PrivateHelpers

private lemma card_kColoringSet_congr_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    (kColoringSet G k).card = (kColoringSet H k).card := by
  refine Finset.card_bij (fun c _ w ↦ c (e.symm w)) ?_ ?_ ?_
  · intro c hc; rw [mem_kColoringSet] at hc ⊢
    exact fun u w huw ↦ hc (e.symm.map_rel_iff.mpr huw)
  · intro c₁ _ c₂ _ heq; funext v; simpa using congrFun heq (e v)
  · intro c hc; rw [mem_kColoringSet] at hc
    exact ⟨fun v ↦ c (e v), mem_kColoringSet.mpr fun _ _ h ↦ hc (e.map_rel_iff.mpr h),
      by funext w; simp⟩

private lemma cliqueFree_three_induce {V : Type*} {G : SimpleGraph V} (htf : G.CliqueFree 3)
    (S : Set V) : (G.induce S).CliqueFree 3 := fun s hs ↦
  htf (s.map ⟨Subtype.val, Subtype.val_injective⟩)
    ⟨fun _ hx _ hy hxy ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hs.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h)), by simpa using hs.2⟩

private lemma degree_induce_le_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (u : S) :
    (G.induce S).degree u ≤ G.degree u.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset] using hw) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma lower_bound_of_le_mul_log_local {Δ k M α : ℝ} (hΔ : 1 ≤ Δ) (hk : 1 < k)
    (hM : 1 ≤ M) (hα1 : α < 1) (hΔk : Δ ≤ k * Real.log k)
    (hbig : (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) ^ (2 / (1 - α)) < Δ) : M * Δ ^ α ≤ k := by
  by_contra hlt; push Not at hlt
  have hΔpos : 0 < Δ := by linarith
  have hMpos : 0 < M := by linarith
  have hMΔ : M * Δ ^ α ≤ M * Δ :=
    mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hΔ hα1.le) hMpos.le
  have hlog_pow : Real.log (M * Δ) ≤ (M * Δ) ^ ((1 - α) / 2) / ((1 - α) / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (mul_pos hMpos hΔpos) ((1 - α) / 2))
    rw [Real.log_rpow (mul_pos hMpos hΔpos)] at h1
    exact (le_div_iff₀' (by linarith)).mpr (by linarith)
  have h2 : Δ ≤ (2 * M ^ (1 + (1 - α) / 2) / (1 - α)) * Δ ^ (α + (1 - α) / 2) := by
    refine (hΔk.trans <| (mul_le_mul hlt.le (Real.log_le_log (by linarith) (hlt.le.trans hMΔ))
      (Real.log_pos hk).le (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans <|
      mul_le_mul_of_nonneg_left hlog_pow
        (mul_nonneg hMpos.le (Real.rpow_nonneg hΔpos.le _))).trans_eq ?_
    rw [Real.mul_rpow hMpos.le hΔpos.le,
      show M ^ (1 + (1 - α) / 2) = M * M ^ ((1 - α) / 2) by
        rw [Real.rpow_add hMpos, Real.rpow_one], Real.rpow_add hΔpos]
    field_simp [(show 1 - α ≠ 0 by linarith)]
  have h3 : Δ ^ ((1 - α) / 2) ≤ 2 * M ^ (1 + (1 - α) / 2) / (1 - α) := by
    have : Δ ^ ((1 - α) / 2) * Δ ^ (α + (1 - α) / 2) = Δ := by
      rw [← Real.rpow_add hΔpos, show (1 - α) / 2 + (α + (1 - α) / 2) = 1 by ring, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hΔpos (α + (1 - α) / 2)]
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hΔpos.le _) h3 (by positivity : 0 ≤ 2 / (1 - α))
  rw [← Real.rpow_mul hΔpos.le,
    show (1 - α) / 2 * (2 / (1 - α)) = 1 by field_simp [(show 1 - α ≠ 0 by linarith)],
    Real.rpow_one] at h4
  exact absurd h4 (not_le.mpr hbig)

private lemma sum_piFinset_prod {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq ι]
    (L : ι → Finset α) (g : ι → α → ℝ) :
    ∑ f ∈ Fintype.piFinset L, ∏ i : ι, g i (f i) = ∏ i : ι, ∑ c ∈ L i, g i c := by
  have := Fintype.ofFinite α
  classical
  let g' : ι → α → ℝ := fun i c ↦ if c ∈ L i then g i c else 0
  have h1 : ∏ i : ι, ∑ c ∈ L i, g i c = ∏ i : ι, ∑ c : α, g' i c :=
    Finset.prod_congr rfl fun i _ ↦ by simp [g', Finset.sum_ite_mem]
  have h2 : ∑ f ∈ Fintype.piFinset L, ∏ i : ι, g i (f i) =
      ∑ f ∈ Fintype.piFinset L, ∏ i : ι, g' i (f i) :=
    Finset.sum_congr rfl fun f hf ↦ Finset.prod_congr rfl fun i _ ↦ by
      simp [g', Fintype.mem_piFinset.mp hf i]
  rw [h1, h2, Fintype.prod_sum]
  refine Finset.sum_subset (Finset.subset_univ (Fintype.piFinset L)) fun f _ hf ↦ ?_
  rw [Fintype.mem_piFinset] at hf; push Not at hf
  obtain ⟨i, hi⟩ := hf
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g', hi])

end PrivateHelpers

/-! ### Section 3.2: Independent Set Short-List Bernoulli-Domination (`cor:ind_set_corr`) -/

section IndepSetBernoulliDomination

/-- Iterated vertex-deletion counting inequality: if every induced subgraph `G[S]` satisfies
`ℓ * |C_k(G[S \ {v}])| ≤ |C_k(G[S])|` for all `v ∈ S`, then deleting any finite subset `J`
satisfies `ℓ ^ |J| * |C_k(G \ J)| ≤ |C_k(G)|`. -/
theorem card_kColoringSet_ge_mul_pow_delete_indepSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hstep : ∀ (S : Set V) (v : S),
      ℓ * ((kColoringSet ((G.induce S).induce ({v}ᶜ : Set S)) k).card : ℝ) ≤
        ((kColoringSet (G.induce S) k).card : ℝ))
    (J : Finset V) :
    ℓ ^ J.card * ((kColoringSet (G.induce ((J : Set V)ᶜ)) k).card : ℝ) ≤
      ((kColoringSet G k).card : ℝ) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    let e : G.induce (((∅ : Finset V) : Set V)ᶜ) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, by simp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [card_kColoringSet_congr_iso e k]
  | @insert v J' hvJ ih =>
    rw [Finset.card_insert_of_notMem hvJ, pow_succ, mul_assoc]
    let S : Set V := (J' : Set V)ᶜ
    let vS : S := ⟨v, hvJ⟩
    let e : G.induce (((insert v J' : Finset V) : Set V)ᶜ) ≃g
        (G.induce S).induce ({vS}ᶜ : Set S) :=
      { toFun := fun w ↦
          ⟨⟨w.1, fun h ↦ w.2 (by simpa [Finset.mem_insert] using Or.inr h)⟩,
            fun h ↦ w.2 (by simpa [Finset.mem_insert] using Or.inl (congrArg Subtype.val h))⟩
        invFun := fun w ↦
          ⟨w.1.1, fun h ↦ by
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h
            rcases h with h | h'
            · exact w.2 (Subtype.ext h)
            · exact w.1.2 h'⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hcard_eq :
        ((kColoringSet (G.induce (((insert v J' : Finset V) : Set V)ᶜ)) k).card : ℝ) =
          ((kColoringSet ((G.induce S).induce ({vS}ᶜ : Set S)) k).card : ℝ) := by
      exact_mod_cast card_kColoringSet_congr_iso e k
    rw [hcard_eq]
    exact (mul_le_mul_of_nonneg_left (hstep S vS) (pow_nonneg hℓ J'.card)).trans ih

/-- Quantitative Bernoulli domination of short lists on an independent set: if `G` is `k`-colourable
and every induced subgraph satisfies `ℓ * |C_k(G[S \ {v}])| ≤ |C_k(G[S])|` with `ℓ > 0`, then on
any independent set `I`, the short-list indicators `1{ℓ_σ(v) ≤ p ℓ}` are `Ber(p)`-dominated under
`uniformKColoringMeasure G k` for every `p ≥ 0`. -/
theorem ind_set_short_lists_bernoulliDominated_of_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hcol : G.Colorable k)
    (hstep : ∀ (S : Set V) (v : S),
      ℓ * ((kColoringSet ((G.induce S).induce ({v}ᶜ : Set S)) k).card : ℝ) ≤
        ((kColoringSet (G.induce S) k).card : ℝ))
    {p : ℝ} (hp : 0 ≤ p) {I : Set V} (hI : G.IsIndepSet I) :
    IsBernoulliDominated (uniformKColoringMeasure G k)
      (fun (v : I) (σ : V → Fin k) ↦
        if (availCountK G k σ v.1 : ℝ) ≤ p * ℓ then (1 : ℝ) else 0) p := by
  have := Fintype.ofFinite V
  classical
  rw [isBernoulliDominated_iff]
  intro J
  let J' : Finset V := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hJ'indep : G.IsIndepSet (J' : Set V) :=
    hI.mono fun _ hx ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact v.2
  have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  let F : Finset (V → Fin k) :=
    (kColoringSet G k).filter (fun σ ↦ ∀ v ∈ J', (availCountK G k σ v : ℝ) ≤ p * ℓ)
  have hprod_eq : ∀ σ : V → Fin k,
      (∏ v ∈ J, fun τ : V → Fin k ↦
        if (availCountK G k τ v.1 : ℝ) ≤ p * ℓ then (1 : ℝ) else 0) σ =
      if ∀ v ∈ J', (availCountK G k σ v : ℝ) ≤ p * ℓ then (1 : ℝ) else 0 := fun σ ↦ by
    rw [Finset.prod_apply]
    by_cases hall : ∀ v ∈ J', (availCountK G k σ v : ℝ) ≤ p * ℓ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
      exact Finset.prod_eq_one fun v hv ↦ by simp [hall v.1 (Finset.mem_map_of_mem _ hv)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]; push Not at hall
      obtain ⟨w, hwJ', hlt⟩ := hall
      obtain ⟨v, hvJ, rfl⟩ := Finset.mem_map.mp hwJ'
      dsimp only [Function.Embedding.coeFn_mk] at hlt
      exact Finset.prod_eq_zero hvJ (by simp [hlt])
  have hint_eq :
      (uniformKColoringMeasure G k)[∏ v ∈ J, fun τ : V → Fin k ↦
          if (availCountK G k τ v.1 : ℝ) ≤ p * ℓ then (1 : ℝ) else 0] =
        (F.card : ℝ) / ((kColoringSet G k).card : ℝ) := by
    rw [uniformKColoringMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul,
      ← div_eq_inv_mul]
    congr 1; simp_rw [hprod_eq]; rw [Finset.sum_boole]
  rw [hint_eq, div_le_iff₀ hGpos]
  let JC : Set V := (J' : Set V)ᶜ
  let H := G.induce JC
  let res : (V → Fin k) → (JC → Fin k) := fun σ u ↦ σ u.1
  have hmaps : ∀ σ ∈ F, res σ ∈ kColoringSet H k := fun σ hσ ↦
    mem_kColoringSet.mpr fun _ _ hab ↦ (mem_kColoringSet.mp (mem_filter.mp hσ).1) hab
  have hF_le : (F.card : ℝ) ≤ ((kColoringSet H k).card : ℝ) * (p * ℓ) ^ J'.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast
    refine (Finset.sum_le_sum fun σ₀ _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    by_cases hgood : ∀ v ∈ J', (availCountKOn G k JC σ₀ v : ℝ) ≤ p * ℓ
    · have hfib_le : (F.filter (fun σ ↦ res σ = σ₀)).card ≤
          (Fintype.piFinset fun v : J' ↦ availColorsKOn G k JC σ₀ v.1).card := by
        refine Finset.card_le_card_of_injOn (fun σ (v : J') ↦ σ v.1) ?_ ?_
        · intro σ hσ; rw [Finset.mem_coe, mem_filter, mem_filter, mem_kColoringSet] at hσ
          exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun v ↦
            mem_availColorsKOn.mpr fun u hu ↦ by rw [← hσ.2]; exact (hσ.1.1 hu).symm)
        · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [Finset.mem_coe, mem_filter] at hσ₁ hσ₂; funext w
          by_cases hw : w ∈ J'
          · exact congrFun heq ⟨w, hw⟩
          · exact (congrFun hσ₁.2 ⟨w, hw⟩).trans (congrFun hσ₂.2 ⟨w, hw⟩).symm
      have hcard_pi :
          ((Fintype.piFinset fun v : J' ↦ availColorsKOn G k JC σ₀ v.1).card : ℝ) =
            ∏ v ∈ J', (availCountKOn G k JC σ₀ v : ℝ) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        simpa only [availCountKOn_def] using
          Finset.prod_coe_sort J' (fun v ↦ ((availColorsKOn G k JC σ₀ v).card : ℝ))
      calc ((F.filter (fun σ ↦ res σ = σ₀)).card : ℝ)
          ≤ ((Fintype.piFinset fun v : J' ↦ availColorsKOn G k JC σ₀ v.1).card : ℝ) := by
            exact_mod_cast hfib_le
        _ = ∏ v ∈ J', (availCountKOn G k JC σ₀ v : ℝ) := hcard_pi
        _ ≤ ∏ _v ∈ J', (p * ℓ) := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hgood
        _ = (p * ℓ) ^ J'.card := by rw [Finset.prod_const]
    · have hemp : F.filter (fun σ ↦ res σ = σ₀) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
          rw [mem_filter, mem_filter] at hσ
          apply hgood; intro v hv
          have hav : availCountKOn G k JC σ₀ v = availCountK G k σ v := by
            rw [availCountKOn_def, availCountK_def, ← hσ.2]
            exact congrArg Finset.card (availColorsKOn_compl_of_isIndepSet hJ'indep σ hv)
          rw [hav]; exact hσ.1.2 v hv
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg (mul_nonneg hp hℓ.le) J'.card
  have hpow := card_kColoringSet_ge_mul_pow_delete_indepSet G k hℓ.le hstep J'
  calc (F.card : ℝ)
      ≤ ((kColoringSet H k).card : ℝ) * (p * ℓ) ^ J'.card := hF_le
    _ = p ^ J'.card * (ℓ ^ J'.card * ((kColoringSet H k).card : ℝ)) := by rw [mul_pow]; ring
    _ ≤ p ^ J'.card * ((kColoringSet G k).card : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hp J'.card)
    _ = p ^ J.card * ((kColoringSet G k).card : ℝ) := by rw [hJ'card]

/-- Short-list Bernoulli domination on independent sets in triangle-free graphs: for every
`ε ∈ (0, 1)`, there exists `Δ₀` such that for all `Δ ≥ Δ₀` and `k` with `Δ ≤ (1 - ε) k ln k`, in
every finite triangle-free graph `G` of maximum degree at most `Δ`, for every `p ≥ 0` and every
independent set `I`, the indicators `1{ℓ_σ(v) ≤ p Δ^(ε/2)}` for `v ∈ I` are `Ber(p)`-dominated
under `uniformKColoringMeasure G k`. -/
theorem ind_set_short_lists_bernoulliDominated (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v ≤ Δ) →
        ∀ {p : ℝ}, 0 ≤ p → ∀ {I : Set V}, G.IsIndepSet I →
          IsBernoulliDominated (uniformKColoringMeasure G k)
            (fun (v : I) (σ : V → Fin k) ↦
              if (availCountK G k σ v.1 : ℝ) ≤ p * (Δ : ℝ) ^ (ε / 2) then (1 : ℝ) else 0) p := by
  obtain ⟨Δ₀, hΔ₀2, hthr⟩ := exists_threshold_main_simp ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg p hp I hI ↦ ?_⟩
  classical
  obtain ⟨_, _, hshort, _, hcc⟩ := hthr Δ hΔ k hΔk
  have hΔ1 : 1 ≤ Δ := by omega
  have hℓpos : 0 < (Δ : ℝ) ^ (ε / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Δ by omega)) (ε / 2)
  have hcol : G.Colorable k := (main_simp_card_ge hε0 hε1 hΔ1 hshort hcc G htf hdeg).1
  have hstep : ∀ (S : Set V) (v : S),
      (Δ : ℝ) ^ (ε / 2) * ((kColoringSet ((G.induce S).induce ({v}ᶜ : Set S)) k).card : ℝ) ≤
        ((kColoringSet (G.induce S) k).card : ℝ) := fun S v ↦
    (main_simp_card_ge hε0 hε1 hΔ1 hshort hcc (G.induce S) (cliqueFree_three_induce htf S)
      (fun u ↦ (degree_induce_le_local G S u).trans (hdeg u.1))).2 v
  exact ind_set_short_lists_bernoulliDominated_of_card_ge G k hℓpos hcol hstep hp hI

end IndepSetBernoulliDomination

/-! ### Section 3.2 & Appendix: Molloy List-Size Concentration (`lem:MOL-list-conc`) -/

section MolloyListConcentration

private lemma piFinset_coupling_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (L : ι → Finset (Fin k)) (x : Fin k) (Y : Finset (Fin k)) (hxY : x ∉ Y)
    (hL' : ∀ i : ι, ((L i).erase x).Nonempty) :
    let Ω := Fintype.piFinset L
    let Ωx := Fintype.piFinset (fun i ↦ (L i).erase x)
    let A := Ω.filter (fun f ↦ ∀ y ∈ Y, ∃ i : ι, f i = y)
    let Ax := Ωx.filter (fun f ↦ ∀ y ∈ Y, ∃ i : ι, f i = y)
    (A.card : ℝ) * (Ωx.card : ℝ) ≤ (Ax.card : ℝ) * (Ω.card : ℝ) := by
  classical
  intro Ω Ωx A Ax
  let L' : ι → Finset (Fin k) := fun i ↦ (L i).erase x
  have hΩx_ne : Ωx.Nonempty :=
    ⟨fun i ↦ (hL' i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hL' i).choose_spec⟩
  have hΩx_pos : (0 : ℝ) < (Ωx.card : ℝ) := by exact_mod_cast hΩx_ne.card_pos
  let K : (ι → Fin k) → (ι → Fin k) → ℝ := fun f f' ↦
    ∏ i : ι, if f i = x then ((L' i).card : ℝ)⁻¹ else if f' i = f i then (1 : ℝ) else 0
  have hK_nn : ∀ f f', 0 ≤ K f f' := fun f f' ↦
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), zero_le_one, le_rfl]
  have hrow : ∀ f ∈ Ω, ∑ f' ∈ Ωx, K f f' = 1 := fun f hf ↦ by
    dsimp only [Ωx, K]
    rw [sum_piFinset_prod (fun i ↦ (L i).erase x)
      (fun i c ↦ if f i = x then ((L' i).card : ℝ)⁻¹ else if c = f i then (1 : ℝ) else 0)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hfx : f i = x
    · have hpos : (0 : ℝ) < ((L' i).card : ℝ) := by exact_mod_cast (hL' i).card_pos
      simp only [hfx, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hpos.ne'
    · have hmem : f i ∈ L' i := Finset.mem_erase.mpr ⟨hfx, Fintype.mem_piFinset.mp hf i⟩
      simp [hfx, hmem, L']
  have hcol : ∀ f' ∈ Ωx, ∑ f ∈ Ω, K f f' = (Ω.card : ℝ) / (Ωx.card : ℝ) := fun f' hf' ↦ by
    dsimp only [Ω, K]
    rw [sum_piFinset_prod L
      (fun i c ↦ if c = x then ((L' i).card : ℝ)⁻¹ else if f' i = c then (1 : ℝ) else 0)]
    have hΩcard : ((Fintype.piFinset L).card : ℝ) = ∏ i : ι, ((L i).card : ℝ) := by
      simp [Fintype.card_piFinset]
    have hΩxcard : (Ωx.card : ℝ) = ∏ i : ι, ((L' i).card : ℝ) := by
      simp [Ωx, L', Fintype.card_piFinset]
    rw [hΩcard, hΩxcard, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hf'i : f' i ∈ L' i := Fintype.mem_piFinset.mp hf' i
    have hf'L : f' i ∈ L i := (Finset.mem_erase.mp hf'i).2
    have hpos : (0 : ℝ) < ((L' i).card : ℝ) := by exact_mod_cast (hL' i).card_pos
    by_cases hxL : x ∈ L i
    · have hL_eq : L i = insert x (L' i) := (Finset.insert_erase hxL).symm
      have hcard_add : ((L i).card : ℝ) = ((L' i).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_erase_add_one hxL).symm
      rw [hcard_add]
      conv_lhs => rw [hL_eq]
      rw [Finset.sum_insert (Finset.notMem_erase x (L i))]
      simp only [↓reduceIte]
      have hsum_rest : ∑ c ∈ L' i,
          (if c = x then ((L' i).card : ℝ)⁻¹ else if f' i = c then (1 : ℝ) else 0) = 1 := by
        have hcongr : ∑ c ∈ L' i,
            (if c = x then ((L' i).card : ℝ)⁻¹ else if f' i = c then (1 : ℝ) else 0) =
            ∑ c ∈ L' i, if f' i = c then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
        rw [hcongr]; simp [hf'i]
      rw [hsum_rest, add_div, div_self hpos.ne', one_div, add_comm]
    · have hL_eq : L' i = L i := Finset.erase_eq_of_notMem hxL
      have hcongr : ∑ c ∈ L i,
          (if c = x then ((L' i).card : ℝ)⁻¹ else if f' i = c then (1 : ℝ) else 0) =
          ∑ c ∈ L i, if f' i = c then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun c hc ↦ by simp [show c ≠ x from fun h ↦ hxL (h ▸ hc)]
      rw [hcongr, hL_eq, div_self (by simpa [hL_eq] using hpos.ne')]; simp [hf'L]
  have hsupp : ∀ f ∈ A, ∀ f' ∈ Ωx, K f f' ≠ 0 → f' ∈ Ax := fun f hf f' hf' hne ↦ by
    rw [mem_filter] at hf ⊢
    refine ⟨hf', fun y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hf.2 y hy
    refine ⟨i, ?_⟩
    have hfac : (if f i = x then ((L' i).card : ℝ)⁻¹ else if f' i = f i then (1 : ℝ) else 0) ≠ 0 :=
      fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hfx : f i ≠ x := fun h ↦ hxY (h ▸ hi ▸ hy)
    simp only [hfx, ↓reduceIte] at hfac
    by_contra hneq; rw [hi] at hfac; exact hfac (by simp [hneq])
  have hmain : (A.card : ℝ) ≤ (Ax.card : ℝ) * ((Ω.card : ℝ) / (Ωx.card : ℝ)) := by
    calc (A.card : ℝ)
        = ∑ _f ∈ A, (1 : ℝ) := by simp
      _ = ∑ f ∈ A, ∑ f' ∈ Ωx, K f f' :=
          Finset.sum_congr rfl fun f hf ↦ (hrow f (mem_filter.mp hf).1).symm
      _ = ∑ f ∈ A, ∑ f' ∈ Ax, K f f' :=
          Finset.sum_congr rfl fun f hf ↦ by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f' hf' hnot ↦ ?_
            by_contra hne; exact hnot (hsupp f hf f' hf' hne)
      _ = ∑ f' ∈ Ax, ∑ f ∈ A, K f f' := Finset.sum_comm
      _ ≤ ∑ f' ∈ Ax, ∑ f ∈ Ω, K f f' :=
          Finset.sum_le_sum fun f' _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ ↦ hK_nn f f'
      _ = ∑ _f' ∈ Ax, ((Ω.card : ℝ) / (Ωx.card : ℝ)) :=
          Finset.sum_congr rfl fun f' hf' ↦ hcol f' (mem_filter.mp hf').1
      _ = (Ax.card : ℝ) * ((Ω.card : ℝ) / (Ωx.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hmain hΩx_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hΩx_pos.ne'] at hmul
  exact hmul

/-- Negative correlation of colour-appearance indicators under independent uniform list choices:
for any nonempty lists `L : ι → Finset (Fin k)`, under `P = uniformOn (Fintype.piFinset L)`, the
events `E_x = {f | ∃ i, f i = x}` satisfy `P[∏ x ∈ X, 1_{E_x}] ≤ ∏ x ∈ X, P[1_{E_x}]` for every
`X : Finset (Fin k)`. -/
theorem piFinset_color_used_neg_corr {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (L : ι → Finset (Fin k)) (hL : ∀ i, (L i).Nonempty) (X : Finset (Fin k)) :
    let P : Measure (ι → Fin k) := uniformOn (Fintype.piFinset L : Set (ι → Fin k))
    let E : Fin k → (ι → Fin k) → ℝ := fun x f ↦ if ∃ i : ι, f i = x then (1 : ℝ) else 0
    P[∏ x ∈ X, E x] ≤ ∏ x ∈ X, P[E x] := by
  classical
  intro P E
  let Ω := Fintype.piFinset L
  have hΩ_ne : Ω.Nonempty :=
    ⟨fun i ↦ (hL i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hL i).choose_spec⟩
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ_ne.card_pos
  have hint_prod : ∀ S : Finset (Fin k), P[∏ x ∈ S, E x] =
      (((Ω.filter (fun f ↦ ∀ x ∈ S, ∃ i : ι, f i = x)).card : ℝ) / (Ω.card : ℝ)) := fun S ↦ by
    dsimp only [P]
    rw [Finset.integral_uniformOn_finset, smul_eq_mul, ← div_eq_inv_mul]
    congr 1
    have hpeq : ∀ f : ι → Fin k,
        (∏ x ∈ S, E x) f = if ∀ x ∈ S, ∃ i : ι, f i = x then (1 : ℝ) else 0 := fun f ↦ by
      rw [Finset.prod_apply]
      by_cases hall : ∀ x ∈ S, ∃ i : ι, f i = x
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
        exact Finset.prod_eq_one fun x hx ↦ by simp [E, hall x hx]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]; push Not at hall
        obtain ⟨x, hxS, hno⟩ := hall
        exact Finset.prod_eq_zero hxS (by simp [E, hno])
    simp_rw [hpeq, Finset.sum_boole]; rfl
  have hint_single : ∀ x : Fin k,
      P[E x] = (((Ω.filter (fun f ↦ ∃ i : ι, f i = x)).card : ℝ) / (Ω.card : ℝ)) := fun x ↦ by
    simpa [Finset.prod_singleton] using hint_prod {x}
  induction X using Finset.induction_on with
  | empty =>
    rw [hint_prod ∅, Finset.prod_empty]; simp [div_self hΩ_pos.ne']
  | @insert x Y hxY ih =>
    conv_rhs => rw [Finset.prod_insert hxY]
    have hEx_nn : 0 ≤ P[E x] := by rw [hint_single]; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hEx_nn)
    rw [hint_prod (insert x Y), hint_single x, hint_prod Y]
    let Ωx := Fintype.piFinset (fun i ↦ (L i).erase x)
    let A := Ω.filter (fun f ↦ ∀ y ∈ Y, ∃ i : ι, f i = y)
    let Ax := Ωx.filter (fun f ↦ ∀ y ∈ Y, ∃ i : ι, f i = y)
    have hΩx_eq : Ωx = Ω.filter (fun f ↦ ∀ i : ι, f i ≠ x) := by
      ext f; simp only [Ωx, Ω, Fintype.mem_piFinset, mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩, fun h i ↦ ⟨h.2 i, h.1 i⟩⟩
    have hcompl_Ω : (Ω.filter (fun f ↦ ∃ i : ι, f i = x)).card + Ωx.card = Ω.card := by
      rw [hΩx_eq]
      simpa [not_exists] using Finset.card_filter_add_card_filter_not (s := Ω)
        (fun f : ι → Fin k ↦ ∃ i : ι, f i = x)
    have hcompl_A :
        (Ω.filter (fun f ↦ ∀ z ∈ insert x Y, ∃ i : ι, f i = z)).card + Ax.card = A.card := by
      rw [show Ω.filter (fun f ↦ ∀ z ∈ insert x Y, ∃ i : ι, f i = z) =
            A.filter (fun f ↦ ∃ i : ι, f i = x) by
          ext f; simp only [A, mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto,
        show Ax = A.filter (fun f ↦ ¬ ∃ i : ι, f i = x) by
          ext f; simp only [Ax, A, hΩx_eq, mem_filter, not_exists]; tauto]
      exact Finset.card_filter_add_card_filter_not (s := A)
        (fun f : ι → Fin k ↦ ∃ i : ι, f i = x)
    by_cases hL' : ∀ i : ι, ((L i).erase x).Nonempty
    · have hcoup := piFinset_coupling_card_le L x Y hxY hL'
      have hΩR : ((Ω.filter (fun f ↦ ∃ i : ι, f i = x)).card : ℝ) = (Ω.card : ℝ) - (Ωx.card : ℝ) :=
        by linarith [show ((Ω.filter (fun f ↦ ∃ i : ι, f i = x)).card : ℝ) + (Ωx.card : ℝ) =
          (Ω.card : ℝ) by exact_mod_cast hcompl_Ω]
      have hAR : ((Ω.filter (fun f ↦ ∀ z ∈ insert x Y, ∃ i : ι, f i = z)).card : ℝ) =
          (A.card : ℝ) - (Ax.card : ℝ) :=
        by linarith [show ((Ω.filter (fun f ↦ ∀ z ∈ insert x Y, ∃ i : ι, f i = z)).card : ℝ) +
          (Ax.card : ℝ) = (A.card : ℝ) by exact_mod_cast hcompl_A]
      rw [hΩR, hAR, div_mul_div_comm, div_le_div_iff₀ hΩ_pos (mul_pos hΩ_pos hΩ_pos)]
      nlinarith
    · push Not at hL'; obtain ⟨i₀, hi₀⟩ := hL'
      have hΩx0 : Ωx.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        fun f hf ↦ by
          have := Fintype.mem_piFinset.mp hf i₀
          rw [hi₀] at this; exact Finset.notMem_empty _ this)
      have hAx0 : Ax.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        fun f hf ↦ by
          have := Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i₀
          rw [hi₀] at this; exact Finset.notMem_empty _ this)
      rw [hΩx0, add_zero] at hcompl_Ω; rw [hAx0, add_zero] at hcompl_A
      rw [hcompl_Ω, hcompl_A, div_self hΩ_pos.ne', one_mul]

/-- Lower-tail Chernoff concentration for the number of unused colours in `Fin k` under
independent uniform list choices `f ∈ Fintype.piFinset L`. -/
theorem piFinset_unused_colors_chernoff_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (L : ι → Finset (Fin k)) (hL : ∀ i, (L i).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P : Measure (ι → Fin k) := uniformOn (Fintype.piFinset L : Set (ι → Fin k))
    let μ : ℝ := ∫ f, ((Finset.univ \ Finset.univ.image f).card : ℝ) ∂P
    P.real {f | ((Finset.univ \ Finset.univ.image f).card : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  classical
  intro P μ
  have hΩ_ne : (Fintype.piFinset L).Nonempty :=
    ⟨fun i ↦ (hL i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hL i).choose_spec⟩
  have hPprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Fintype.piFinset L).finite_toSet (Finset.coe_nonempty.mpr hΩ_ne)
  let X : Fin k → (ι → Fin k) → ℝ := fun x f ↦ if ∀ i : ι, f i ≠ x then (1 : ℝ) else 0
  have hXm : ∀ x ∈ (Finset.univ : Finset (Fin k)), AEMeasurable (X x) P := fun x _ ↦
    (measurable_of_countable (X x)).aemeasurable
  have hX01 : ∀ x ∈ (Finset.univ : Finset (Fin k)), ∀ f, X x f = 0 ∨ X x f = 1 := fun x _ f ↦ by
    dsimp [X]; split_ifs <;> simp
  have hcompl : ∀ x : Fin k, (1 - X x : (ι → Fin k) → ℝ) =
      fun f ↦ if ∃ i : ι, f i = x then (1 : ℝ) else 0 := fun x ↦ by
    ext f; simp only [Pi.sub_apply, Pi.one_apply, X]
    by_cases h : ∃ i : ι, f i = x
    · have hn : ¬ ∀ i : ι, f i ≠ x := by simpa using h
      simp [h, hn]
    · have ha : ∀ i : ι, f i ≠ x := by simpa using h
      simp [ha]
  have hnc : ∀ J ⊆ (Finset.univ : Finset (Fin k)), P[∏ x ∈ J, (1 - X x)] ≤ ∏ x ∈ J, P[1 - X x] :=
    fun J _ ↦ by simp_rw [hcompl]; exact piFinset_color_used_neg_corr L hL J
  have hsum_X : ∀ f : ι → Fin k,
      ∑ x ∈ (Finset.univ : Finset (Fin k)), X x f =
        ((Finset.univ \ Finset.univ.image f).card : ℝ) := fun f ↦ by
    simp only [X, Finset.sum_boole]; congr 2; ext x
    simp [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
  have hμ_eq : ∑ x ∈ (Finset.univ : Finset (Fin k)), P[X x] = μ := by
    dsimp only [μ, P]
    simp_rw [Finset.integral_uniformOn_finset, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun f _ ↦ hsum_X f
  have hch := chernoff_lower_of_neg_corr_complement (P := P) (s := Finset.univ) hXm hX01 hnc hδ0 hδ1
  simp_rw [hsum_X, hμ_eq] at hch
  simpa [neg_mul, neg_div] using hch

/-- Finite set of proper `k`-colourings of `G \ {v}` extending a fixed partial assignment `σ₀`
on `G \ N[v]`. -/
noncomputable def extensionsToDelete {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k) :
    Finset (({v}ᶜ : Set V) → Fin k) := by
  classical
  exact (kColoringSet (G.induce ({v}ᶜ : Set V)) k).filter
    (fun σ ↦ ∀ w : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V),
      σ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩ = σ₀ w)

/-- Definitional expansion of `extensionsToDelete`. -/
lemma extensionsToDelete_def {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V)
    (σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k) :
    extensionsToDelete G k v σ₀ =
      @Finset.filter _ (fun σ ↦ ∀ w : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V),
          σ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩ = σ₀ w)
        (Classical.decPred _) (kColoringSet (G.induce ({v}ᶜ : Set V)) k) := by
  rfl

/-- Membership characterization of `extensionsToDelete`. -/
@[simp]
lemma mem_extensionsToDelete {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} {v : V}
    {σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k}
    {σ : ({v}ᶜ : Set V) → Fin k} :
    σ ∈ extensionsToDelete G k v σ₀ ↔
      σ ∈ kColoringSet (G.induce ({v}ᶜ : Set V)) k ∧
        ∀ w : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V),
          σ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩ = σ₀ w := by
  classical simp [extensionsToDelete]

private lemma extensionsToDelete_bij_piFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (htf : G.CliqueFree 3) (v : V)
    (σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k)
    (hExt : (extensionsToDelete G k v σ₀).Nonempty) :
    let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
    let L₀ : N → Finset (Fin k) := fun u ↦
      availColorsKOn G k (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) σ₀ u.1.1
    (∀ u : N, (L₀ u).Nonempty) ∧
    (∀ (P : (({v}ᶜ : Set V) → Fin k) → Prop) (Q : (N → Fin k) → Prop)
      [DecidablePred P] [DecidablePred Q],
      (∀ σ ∈ extensionsToDelete G k v σ₀, P σ ↔ Q (fun u : N ↦ σ u.1)) →
      ((extensionsToDelete G k v σ₀).filter P).card = ((Fintype.piFinset L₀).filter Q).card) ∧
    (∀ (f : (({v}ᶜ : Set V) → Fin k) → ℝ) (g : (N → Fin k) → ℝ),
      (∀ σ ∈ extensionsToDelete G k v σ₀, f σ = g (fun u : N ↦ σ u.1)) →
      ∑ σ ∈ extensionsToDelete G k v σ₀, f σ = ∑ c ∈ Fintype.piFinset L₀, g c) := by
  intro N L₀
  obtain ⟨σ_ref, hσ_ref⟩ := hExt
  rw [mem_extensionsToDelete, mem_kColoringSet] at hσ_ref
  have hmaps : ∀ σ ∈ extensionsToDelete G k v σ₀, (fun u : N ↦ σ u.1) ∈ Fintype.piFinset L₀ :=
    fun σ hσ ↦ by
      rw [mem_extensionsToDelete, mem_kColoringSet] at hσ
      refine Fintype.mem_piFinset.mpr fun u ↦ mem_availColorsKOn.mpr fun w hw ↦ ?_
      rw [← hσ.2 w]; exact (hσ.1 (u := u.1) (v := ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩) hw).symm
  have hinj : ∀ σ₁ ∈ extensionsToDelete G k v σ₀, ∀ σ₂ ∈ extensionsToDelete G k v σ₀,
      (fun u : N ↦ σ₁ u.1) = (fun u : N ↦ σ₂ u.1) → σ₁ = σ₂ := fun σ₁ h₁ σ₂ h₂ heq ↦ by
    rw [mem_extensionsToDelete] at h₁ h₂; funext w
    by_cases hadj : G.Adj v w.1
    · exact congrFun heq ⟨w, mem_filter.mpr ⟨mem_univ w, hadj⟩⟩
    · have hw_out : w.1 ∈ ({v} ∪ G.neighborSet v : Set V)ᶜ :=
        fun hmem ↦ hmem.elim (fun h ↦ w.2 h) hadj
      exact (h₁.2 ⟨w.1, hw_out⟩).trans (h₂.2 ⟨w.1, hw_out⟩).symm
  have hsurj : ∀ c ∈ Fintype.piFinset L₀,
      ∃ σ ∈ extensionsToDelete G k v σ₀, (fun u : N ↦ σ u.1) = c := fun c hc ↦ by
    rw [Fintype.mem_piFinset] at hc
    let σ : ({v}ᶜ : Set V) → Fin k := fun w ↦
      if hw : G.Adj v w.1 then c ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
      else σ₀ ⟨w.1, fun h ↦ h.elim (fun hv ↦ w.2 hv) hw⟩
    refine ⟨σ, mem_extensionsToDelete.mpr ⟨mem_kColoringSet.mpr ?_, ?_⟩, ?_⟩
    · intro a b hab
      by_cases ha : G.Adj v a.1 <;> by_cases hb : G.Adj v b.1
      · exact (G.isIndepSet_neighborSet_of_triangleFree htf v ha hb (G.ne_of_adj hab) hab).elim
      · simp only [σ, ha, hb, ↓reduceDIte]
        exact ((mem_availColorsKOn.mp (hc ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩))
          ⟨b.1, fun h ↦ h.elim (fun hv ↦ b.2 hv) hb⟩ hab).symm
      · simp only [σ, ha, hb, ↓reduceDIte]
        exact (mem_availColorsKOn.mp (hc ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩))
          ⟨a.1, fun h ↦ h.elim (fun hv ↦ a.2 hv) ha⟩ hab.symm
      · simp only [σ, ha, hb, ↓reduceDIte]
        rw [← hσ_ref.2 ⟨a.1, fun h ↦ h.elim (fun hv ↦ a.2 hv) ha⟩,
          ← hσ_ref.2 ⟨b.1, fun h ↦ h.elim (fun hv ↦ b.2 hv) hb⟩]
        exact hσ_ref.1 hab
    · intro w; simp only [σ, show ¬ G.Adj v w.1 from fun h ↦ w.2 (Or.inr h), ↓reduceDIte]
    · funext u; simp [σ, (mem_filter.mp u.2).2]
  refine ⟨fun u ↦ ⟨σ_ref u.1, Fintype.mem_piFinset.mp (hmaps σ_ref (mem_extensionsToDelete.mpr
    ⟨mem_kColoringSet.mpr hσ_ref.1, hσ_ref.2⟩)) u⟩, ?_, ?_⟩
  · intro P Q _ _ hPQ
    refine Finset.card_bij (fun σ _ (u : N) ↦ σ u.1)
      (fun σ hσ ↦ mem_filter.mpr ⟨hmaps σ (mem_filter.mp hσ).1,
        (hPQ σ (mem_filter.mp hσ).1).mp (mem_filter.mp hσ).2⟩)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ hinj σ₁ (mem_filter.mp h₁).1 σ₂ (mem_filter.mp h₂).1 heq)
      (fun c hc ↦ let ⟨σ, hσ, hσc⟩ := hsurj c (mem_filter.mp hc).1
        ⟨σ, mem_filter.mpr ⟨hσ, (hPQ σ hσ).mpr (hσc.symm ▸ (mem_filter.mp hc).2)⟩, hσc⟩)
  · intro f g hfg
    exact Finset.sum_bij (fun σ _ (u : N) ↦ σ u.1) hmaps hinj
      (fun c hc ↦ let ⟨σ, hσ, hσc⟩ := hsurj c hc; ⟨σ, hσ, hσc⟩) hfg

/-- Molloy's list-size concentration lemma for extensions to `G \ {v}`: for a finite triangle-free
graph `G`, vertex `v`, and partial assignment `σ₀` on `G \ N[v]` admitting at least one proper
`k`-colouring extension to `G \ {v}`, under the uniform measure `P` on extensions of `σ₀` to
`G \ {v}` with mean `μ = E[ℓ_σ(v)]`, for every `δ ∈ (0, 1)`,
`P(ℓ_σ(v) ≤ (1 - δ) μ) ≤ exp (-δ^2 μ / 2)`. -/
theorem mol_list_conc_delete {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (htf : G.CliqueFree 3) (v : V)
    (σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k)
    (hExt : (extensionsToDelete G k v σ₀).Nonempty)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P : Measure (({v}ᶜ : Set V) → Fin k) :=
      uniformOn (extensionsToDelete G k v σ₀ : Set (({v}ᶜ : Set V) → Fin k))
    let μ : ℝ := ∫ σ, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ∂P
    P.real {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  have := Fintype.ofFinite V
  classical
  intro P μ
  let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
  let L₀ : N → Finset (Fin k) := fun u ↦
    availColorsKOn G k (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) σ₀ u.1.1
  obtain ⟨hL₀_ne, hbij_card, hbij_sum⟩ := extensionsToDelete_bij_piFinset G k htf v σ₀ hExt
  have hav_eq : ∀ σ : ({v}ᶜ : Set V) → Fin k,
      availCountKOn G k ({v}ᶜ : Set V) σ v =
        (Finset.univ \ Finset.univ.image (fun u : N ↦ σ u.1)).card := fun σ ↦ by
    rw [availCountKOn_def]; congr 1; ext c
    simp only [mem_availColorsKOn, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
    exact ⟨fun hc u ↦ hc u.1 (mem_filter.mp u.2).2,
      fun hc u hu ↦ hc ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩⟩
  have hcard_eq : (extensionsToDelete G k v σ₀).card = (Fintype.piFinset L₀).card := by
    simpa only [Finset.filter_true] using
      hbij_card (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  let Q : Measure (N → Fin k) := uniformOn (Fintype.piFinset L₀ : Set (N → Fin k))
  let μQ : ℝ := ∫ f, ((Finset.univ \ Finset.univ.image f).card : ℝ) ∂Q
  have hμ_eq : μ = μQ := by
    dsimp only [μ, μQ, P, Q]
    rw [Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset, hcard_eq]
    congr 1; exact hbij_sum _ _ fun σ _ ↦ by exact_mod_cast hav_eq σ
  have hprob_eq :
      P.real {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * μ} =
        Q.real {f | ((Finset.univ \ Finset.univ.image f).card : ℝ) ≤ (1 - δ) * μQ} := by
    dsimp only [P, Q]
    rw [uniformOn_finset_real_setOf, uniformOn_finset_real_setOf, hcard_eq, hμ_eq]
    congr 1
    exact_mod_cast hbij_card
      (fun σ ↦ (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * μQ)
      (fun f ↦ ((Finset.univ \ Finset.univ.image f).card : ℝ) ≤ (1 - δ) * μQ)
      (fun σ _ ↦ by rw [hav_eq σ])
  rw [hprob_eq, hμ_eq]
  exact piFinset_unused_colors_chernoff_lower L₀ hL₀_ne hδ0 hδ1

end MolloyListConcentration

/-! ### Section 3.2: Exponential List Concentration (`cor:exp-list-conc`) -/

section ExpListConcentration

private lemma exists_threshold_exp_list_conc (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, 2 ≤ Δ₀ ∧ ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      2 ≤ k ∧
      7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5 ∧
      (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
        Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) := by
  obtain ⟨Δ₁, hΔ₁2, hthr⟩ := exists_threshold_main_simp ε hε0 hε1
  let t₁ : ℕ := Nat.ceil (5 / ε); let M : ℝ := 35 * (t₁ : ℝ) / ε
  have ht₁_ge1 : (1 : ℝ) ≤ (t₁ : ℝ) := by
    exact_mod_cast (Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity) : 0 < t₁)
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 35 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    nlinarith [show M = (35 / ε) * (t₁ : ℝ) by dsimp [M]; ring]
  let r : ℝ := (2 * M ^ (1 + (1 - (1 - ε / 2)) / 2) / (1 - (1 - ε / 2))) ^
    (2 / (1 - (1 - ε / 2)))
  refine ⟨max Δ₁ (Nat.ceil r + 1), hΔ₁2.trans (le_max_left _ _), fun Δ hΔ k hΔk ↦ ?_⟩
  obtain ⟨hk2, _, _, _, hcc⟩ := hthr Δ ((le_max_left _ _).trans hΔ) k hΔk
  have hΔ2 : 2 ≤ Δ := hΔ₁2.trans ((le_max_left _ _).trans hΔ)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (show 1 ≤ Δ by omega)
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hΔ_klogk : (Δ : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) :=
    hΔk.trans (by nlinarith [mul_pos (by linarith : (0 : ℝ) < (k : ℝ)) (Real.log_pos hkgt1)])
  have hΔr : r < (Δ : ℝ) := by
    have : (Nat.ceil r : ℝ) + 1 ≤ (Δ : ℝ) := by
      exact_mod_cast (le_max_right Δ₁ (Nat.ceil r + 1)).trans hΔ
    linarith [Nat.le_ceil r]
  have hneed := lower_bound_of_le_mul_log_local hΔge1 hkgt1 hM_ge1 (by linarith) hΔ_klogk hΔr
  refine ⟨hk2, ?_, hcc⟩
  rw [show 7 * (t₁ : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) =
      (ε / 5) * (M * (Δ : ℝ) ^ (1 - ε / 2)) by
    rw [mul_div_assoc, show (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) = (Δ : ℝ) ^ (1 - ε / 2) by
      rw [Real.rpow_sub hΔpos, Real.rpow_one]]
    dsimp [M]; field_simp [hε0.ne']; ring]
  linarith [mul_le_mul_of_nonneg_left hneed (by positivity : (0 : ℝ) ≤ ε / 5)]

private lemma exp_list_conc_good_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ k : ℕ}
    (hΔ : 1 ≤ Δ) (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (h7 : 7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5)
    (hcc : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (v : V)
    (σ₀ : (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) → Fin k)
    (hExt : (extensionsToDelete G k v σ₀).Nonempty)
    (hlt : (((Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)).filter
        (fun u ↦ availCountKOn G k (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) σ₀ u.1 ≤
          Nat.ceil (5 / ε))).card : ℝ) <
      7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2)) :
    (((extensionsToDelete G k v σ₀).filter (fun σ ↦
        (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * (Δ : ℝ) ^ (ε / 2))).card : ℝ) ≤
      Real.exp (-(δ ^ 2 * (Δ : ℝ) ^ (ε / 2) / 2)) * ((extensionsToDelete G k v σ₀).card : ℝ) := by
  classical
  let t : ℕ := Nat.ceil (5 / ε); let ℓ : ℝ := (Δ : ℝ) ^ (ε / 2)
  have ht1 : 1 ≤ t := Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Δ by omega)) (ε / 2)
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hkzero : (k : ℝ) = 0 := le_antisymm (not_lt.mp hk0) (Nat.cast_nonneg k)
    rw [hkzero, mul_zero, zero_mul] at hcc; linarith
  let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
  have hN_card : N.card ≤ Δ := (by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun u hu ↦ by
        rw [Finset.mem_coe, mem_filter] at hu
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]; exact hu.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) : N.card ≤ G.degree v).trans (hdeg v)
  let P₀ : Measure (({v}ᶜ : Set V) → Fin k) :=
    uniformOn (extensionsToDelete G k v σ₀ : Set (({v}ᶜ : Set V) → Fin k))
  let μ₀ : ℝ := ∫ σ, (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ∂P₀
  have hExt_pos : (0 : ℝ) < ((extensionsToDelete G k v σ₀).card : ℝ) := by
    exact_mod_cast hExt.card_pos
  let L₀ : N → Finset (Fin k) := fun u ↦
    availColorsKOn G k (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) σ₀ u.1.1
  obtain ⟨hL₀_ne, hbij_card, hbij_sum⟩ := extensionsToDelete_bij_piFinset G k htf v σ₀ hExt
  have hcard_eq : (extensionsToDelete G k v σ₀).card = (Fintype.piFinset L₀).card := by
    simpa only [Finset.filter_true] using
      hbij_card (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have hav_im : ∀ σ : ({v}ᶜ : Set V) → Fin k, availCountKOn G k ({v}ᶜ : Set V) σ v =
      (Finset.univ \ Finset.univ.image (fun u : N ↦ σ u.1)).card := fun σ ↦ by
    rw [availCountKOn_def]; congr 1; ext c
    simp only [mem_availColorsKOn, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
    exact ⟨fun hc u ↦ hc u.1 (mem_filter.mp u.2).2,
      fun hc u hu ↦ hc ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩⟩
  have hμ₀_eq : μ₀ = ((Fintype.piFinset L₀).card : ℝ)⁻¹ *
      ∑ f ∈ Fintype.piFinset L₀, ((Finset.univ \ Finset.univ.image f).card : ℝ) := by
    dsimp only [μ₀, P₀]; rw [Finset.integral_uniformOn_finset, smul_eq_mul, hcard_eq]
    congr 1; exact hbij_sum _ _ fun σ _ ↦ by exact_mod_cast hav_im σ
  have hsc_eq : (Finset.univ.filter fun u : N ↦ (L₀ u).card ≤ t).card =
      (N.filter (fun u ↦ availCountKOn G k (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V)
        σ₀ u.1 ≤ t)).card :=
    Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ mem_filter.mpr ⟨u.2, by rw [availCountKOn_def]; exact (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩,
        mem_filter.mpr ⟨mem_univ _, by
          have h := (mem_filter.mp hu).2; rwa [availCountKOn_def] at h⟩,
        rfl⟩)
  have hμ₀_ge : ℓ ≤ μ₀ := by
    have hdet := det_coupon_collector_finset_fin L₀ hL₀_ne ht1
    rw [Fintype.card_coe, hsc_eq, ← hμ₀_eq] at hdet
    calc ℓ ≤ (1 - ε / 5) * (k : ℝ) *
            Real.exp (-(1 + 1 / (t : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))) := hcc
      _ = couponConvexFun ((1 + 1 / (t : ℝ)) * (Δ : ℝ)) ((1 - ε / 5) * (k : ℝ)) := by
          rw [couponConvexFun_of_pos (mul_pos (by linarith) hkpos)]; congr 2; ring
      _ ≤ couponConvexFun ((1 + 1 / (t : ℝ)) * (N.card : ℝ)) ((1 - ε / 5) * (k : ℝ)) :=
          couponConvexFun_anti_left
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hN_card) (by positivity)) _
      _ ≤ couponConvexFun ((1 + 1 / (t : ℝ)) * (N.card : ℝ))
            ((k : ℝ) - ((N.filter (fun u ↦ availCountKOn G k
              (({v} ∪ G.neighborSet v : Set V)ᶜ : Set V) σ₀ u.1 ≤ t)).card : ℝ)) :=
          monotone_couponConvexFun (by positivity) (by linarith)
      _ ≤ μ₀ := hdet
  have hmol := mol_list_conc_delete G k htf v σ₀ hExt hδ0 hδ1
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_uniformOn (extensionsToDelete G k v σ₀).finite_toSet
      (Finset.coe_nonempty.mpr hExt)
  have hprob_le : P₀.real {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * ℓ} ≤
      Real.exp (-(δ ^ 2 * ℓ / 2)) := by
    have hsub : {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * ℓ} ⊆
        {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * μ₀} := fun σ hσ ↦
      (Set.mem_ofPred_eq.mp hσ).trans (mul_le_mul_of_nonneg_left hμ₀_ge (by linarith))
    refine ((measureReal_mono hsub (measure_ne_top P₀ _)).trans hmol).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left hμ₀_ge (by positivity : 0 ≤ δ ^ 2 / 2)]
  dsimp only [P₀] at hprob_le
  rw [uniformOn_finset_real_setOf] at hprob_le
  exact (div_le_iff₀ hExt_pos).mp hprob_le

private lemma exp_list_conc_bad_prob {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ k : ℕ}
    (hΔ : 1 ≤ Δ) (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hshort : (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5)
    (hcc : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ)))) (v : V) :
    let H := G.induce ({v}ᶜ : Set V)
    let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
    let σ_thr : ℝ := 7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2)
    (uniformKColoringMeasure H k).real
        {σ | σ_thr ≤ ((N.filter (fun u ↦ availCountK H k σ u ≤ Nat.ceil (5 / ε))).card : ℝ)} ≤
      Real.exp (-σ_thr) := by
  classical
  intro H N σ_thr
  let t : ℕ := Nat.ceil (5 / ε); let ℓ : ℝ := (Δ : ℝ) ^ (ε / 2)
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Δ by omega)) (ε / 2)
  have hHtf : H.CliqueFree 3 := cliqueFree_three_induce htf ({v}ᶜ : Set V)
  have hHdeg : ∀ u : ({v}ᶜ : Set V), H.degree u ≤ Δ :=
    fun u ↦ (degree_induce_le_local G ({v}ᶜ : Set V) u).trans (hdeg u.1)
  have hHcol : H.Colorable k := (main_simp_card_ge hε0 hε1 hΔ hshort hcc H hHtf hHdeg).1
  have hHstep : ∀ (S : Set ({v}ᶜ : Set V)) (u : S),
      ℓ * ((kColoringSet ((H.induce S).induce ({u}ᶜ : Set S)) k).card : ℝ) ≤
        ((kColoringSet (H.induce S) k).card : ℝ) := fun S u ↦
    (main_simp_card_ge hε0 hε1 hΔ hshort hcc (H.induce S) (cliqueFree_three_induce hHtf S)
      (fun w ↦ (degree_induce_le_local H S w).trans (hHdeg w.1))).2 u
  have hPH_prob : IsProbabilityMeasure (uniformKColoringMeasure H k) :=
    isProbabilityMeasure_uniformKColoringMeasure hHcol
  have hN_card : N.card ≤ Δ := (by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun u hu ↦ by
        rw [Finset.mem_coe, mem_filter] at hu
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]; exact hu.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) : N.card ≤ G.degree v).trans (hdeg v)
  have hN_indep : H.IsIndepSet (N : Set ({v}ᶜ : Set V)) := fun u hu w hw _ hadj ↦ by
    simp only [Finset.mem_coe, N, mem_filter, mem_univ, true_and] at hu hw
    exact G.isIndepSet_neighborSet_of_triangleFree htf v hu hw (G.ne_of_adj hadj) hadj
  let p : ℝ := (t : ℝ) / ℓ
  have hp_nn : 0 ≤ p := by positivity
  have hpℓ : p * ℓ = (t : ℝ) := div_mul_cancel₀ _ hℓpos.ne'
  have hdom : IsBernoulliDominated (uniformKColoringMeasure H k)
      (fun (u : (N : Set ({v}ᶜ : Set V))) (σ : ({v}ᶜ : Set V) → Fin k) ↦
        if (availCountK H k σ u.1 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) p := by
    simpa only [hpℓ] using
      ind_set_short_lists_bernoulliDominated_of_card_ge H k hℓpos hHcol hHstep hp_nn hN_indep
  have hcard_coe : ((Finset.univ : Finset (N : Set ({v}ᶜ : Set V))).card : ℝ) = (N.card : ℝ) := by
    rw [Finset.card_univ]
    exact_mod_cast (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
      (Fintype.card_coe N)
  have hσ_ge : 7 * (p * ((Finset.univ : Finset (N : Set ({v}ᶜ : Set V))).card : ℝ)) ≤ σ_thr := by
    rw [hcard_coe]
    dsimp only [p, σ_thr, t, ℓ]
    rw [show 7 * ((Nat.ceil (5 / ε) : ℝ) / (Δ : ℝ) ^ (ε / 2) * (N.card : ℝ)) =
      7 * (Nat.ceil (5 / ε) : ℝ) * (N.card : ℝ) / (Δ : ℝ) ^ (ε / 2) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN_card) (by positivity)) hℓpos.le
  have hch := hdom.chernoff_upper_exp_of_seven_mul (s := Finset.univ) hp_nn
    (fun u _ ↦ (measurable_of_countable _).aemeasurable) (fun u _ σ ↦ by split_ifs <;> simp) hσ_ge
  convert hch using 2
  ext σ; simp only [Set.mem_ofPred_eq]
  have hsum : (∑ u : (N : Set ({v}ᶜ : Set V)),
      if (availCountK H k σ u.1 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) =
      ((N.filter (fun u ↦ availCountK H k σ u ≤ t)).card : ℝ) := by
    rw [Finset.sum_boole]; congr 1
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ mem_filter.mpr ⟨u.2, by exact_mod_cast (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (mem_filter.mp hu).1⟩,
        mem_filter.mpr ⟨mem_univ _, by exact_mod_cast (mem_filter.mp hu).2⟩, rfl⟩)
  rw [hsum]

private lemma exp_list_conc_quantitative {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ k : ℕ}
    (hΔ : 1 ≤ Δ)
    (h7 : 7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / (Δ : ℝ) ^ (ε / 2) ≤ ε * (k : ℝ) / 5)
    (hcc : (Δ : ℝ) ^ (ε / 2) ≤ (1 - ε / 5) * (k : ℝ) *
      Real.exp (-(1 + 1 / (Nat.ceil (5 / ε) : ℝ)) * (Δ : ℝ) / ((1 - ε / 5) * (k : ℝ))))
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (v : V) :
    (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
        {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * (Δ : ℝ) ^ (ε / 2)} ≤
      2 * Real.exp (-(δ ^ 2 * (Δ : ℝ) ^ (ε / 2) / 2)) := by
  classical
  let t : ℕ := Nat.ceil (5 / ε); let ℓ : ℝ := (Δ : ℝ) ^ (ε / 2)
  have ht1 : 1 ≤ t := Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos hΔpos (ε / 2)
  have hshort : (Δ : ℝ) * (t : ℝ) / ℓ ≤ ε * (k : ℝ) / 5 := by
    have hnn : 0 ≤ (t : ℝ) * (Δ : ℝ) / ℓ := by positivity
    linarith [show 7 * (t : ℝ) * (Δ : ℝ) / ℓ = 7 * ((t : ℝ) * (Δ : ℝ) / ℓ) by ring,
      show (Δ : ℝ) * (t : ℝ) / ℓ = (t : ℝ) * (Δ : ℝ) / ℓ by ring]
  let H := G.induce ({v}ᶜ : Set V)
  have hHcol : H.Colorable k := (main_simp_card_ge hε0 hε1 hΔ hshort hcc H
    (cliqueFree_three_induce htf _) (fun u ↦ (degree_induce_le_local G _ u).trans (hdeg u.1))).1
  have hHpos : (0 : ℝ) < ((kColoringSet H k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hHcol).card_pos
  let N : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1)
  let σ_thr : ℝ := 7 * (t : ℝ) * (Δ : ℝ) / ℓ
  let S_out : Set V := ({v} ∪ G.neighborSet v : Set V)ᶜ
  let res : (({v}ᶜ : Set V) → Fin k) → (S_out → Fin k) :=
    fun σ w ↦ σ ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩
  let img : Finset (S_out → Fin k) := (kColoringSet H k).image res
  have hmaps : ∀ σ ∈ kColoringSet H k, res σ ∈ img := fun σ hσ ↦ Finset.mem_image_of_mem res hσ
  have hfib_eq : ∀ σ₀ : S_out → Fin k,
      (kColoringSet H k).filter (fun σ ↦ res σ = σ₀) = extensionsToDelete G k v σ₀ := fun σ₀ ↦ by
    ext σ; simp only [mem_filter, mem_extensionsToDelete, res, funext_iff]; rfl
  let sc₀ : (S_out → Fin k) → ℕ :=
    fun σ₀ ↦ (N.filter (fun u ↦ availCountKOn G k S_out σ₀ u.1 ≤ t)).card
  have hsc_eq : ∀ (σ₀ : S_out → Fin k) (σ : ({v}ᶜ : Set V) → Fin k),
      σ ∈ extensionsToDelete G k v σ₀ →
        (N.filter (fun u ↦ availCountK H k σ u ≤ t)).card = sc₀ σ₀ := fun σ₀ σ hσ ↦ by
    rw [mem_extensionsToDelete] at hσ; congr 1; ext u; simp only [mem_filter]
    refine and_congr_right fun hu ↦ ?_
    have hav : availCountK H k σ u = availCountKOn G k S_out σ₀ u.1 := by
      rw [availCountK_def, availCountKOn_def]; congr 1; ext c
      simp only [mem_availColorsK, mem_availColorsKOn]
      refine ⟨fun hc w hw ↦ by rw [← hσ.2 w]; exact hc ⟨w.1, fun h ↦ w.2 (Or.inl h)⟩ hw,
        fun hc w hw ↦ ?_⟩
      have hw_out : w.1 ∈ S_out := fun hmem ↦ hmem.elim (fun hv ↦ w.2 hv) fun hadj ↦
        G.isIndepSet_neighborSet_of_triangleFree htf v (mem_filter.mp hu).2 hadj
          (G.ne_of_adj hw) hw
      have := hc ⟨w.1, hw_out⟩ hw; rwa [← hσ.2 ⟨w.1, hw_out⟩] at this
    rw [hav]
  let E_low : (({v}ᶜ : Set V) → Fin k) → Prop :=
    fun σ ↦ (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * ℓ
  let F_bad := (kColoringSet H k).filter
    (fun σ ↦ σ_thr ≤ ((N.filter (fun u ↦ availCountK H k σ u ≤ t)).card : ℝ))
  have hsplit : (((kColoringSet H k).filter E_low).card : ℝ) ≤
      (F_bad.card : ℝ) + Real.exp (-(δ ^ 2 * ℓ / 2)) * ((kColoringSet H k).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun σ hσ ↦ hmaps σ (mem_filter.mp hσ).1 :
        ∀ σ ∈ (kColoringSet H k).filter E_low, res σ ∈ img)]
    push_cast
    have hstep1 : ∑ σ₀ ∈ img,
        ((((kColoringSet H k).filter E_low).filter (fun σ ↦ res σ = σ₀)).card : ℝ) ≤
        ∑ σ₀ ∈ img, if σ_thr ≤ (sc₀ σ₀ : ℝ) then ((extensionsToDelete G k v σ₀).card : ℝ)
          else Real.exp (-(δ ^ 2 * ℓ / 2)) * ((extensionsToDelete G k v σ₀).card : ℝ) := by
      refine Finset.sum_le_sum fun σ₀ hσ₀ ↦ ?_
      have hfeq : ((kColoringSet H k).filter E_low).filter (fun σ ↦ res σ = σ₀) =
          (extensionsToDelete G k v σ₀).filter E_low := by
        rw [← hfib_eq]; ext σ; simp only [mem_filter]; tauto
      rw [hfeq]
      split_ifs with hge
      · exact_mod_cast Finset.card_filter_le _ _
      · obtain ⟨σ_w, hσ_w, hres_w⟩ := Finset.mem_image.mp hσ₀
        have hExt : (extensionsToDelete G k v σ₀).Nonempty :=
          ⟨σ_w, by rw [← hfib_eq]; exact mem_filter.mpr ⟨hσ_w, hres_w⟩⟩
        exact exp_list_conc_good_fiber G hε0 hε1 hΔ htf hdeg h7 hcc hδ0 hδ1 v σ₀ hExt
          (not_le.mp hge)
    refine hstep1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not img (fun σ₀ ↦ σ_thr ≤ (sc₀ σ₀ : ℝ))]
    refine add_le_add ?_ ?_
    · have hmaps_bad : ∀ σ ∈ F_bad, res σ ∈ img.filter (fun σ₀ ↦ σ_thr ≤ (sc₀ σ₀ : ℝ)) :=
        fun σ hσ ↦ by
          rw [mem_filter] at hσ ⊢
          refine ⟨hmaps σ hσ.1, ?_⟩
          have hmem : σ ∈ extensionsToDelete G k v (res σ) := by
            rw [← hfib_eq]; exact mem_filter.mpr ⟨hσ.1, rfl⟩
          have hle := hσ.2
          rwa [hsc_eq (res σ) σ hmem] at hle
      rw [Finset.card_eq_sum_card_fiberwise hmaps_bad]; push_cast
      refine Finset.sum_le_sum fun σ₀ hσ₀ ↦ ?_
      have hge := (mem_filter.mp hσ₀).2
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hge).elim)]
      have hsub_eq : F_bad.filter (fun σ ↦ res σ = σ₀) = extensionsToDelete G k v σ₀ := by
        ext σ; simp only [F_bad, mem_filter, ← hfib_eq]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ?_⟩
        have hmem : σ ∈ extensionsToDelete G k v σ₀ := by rw [← hfib_eq]; exact mem_filter.mpr h
        rw [hsc_eq σ₀ σ hmem]; exact ⟨⟨h.1, hge⟩, h.2⟩
      rw [hsub_eq]
    · have htot : ((kColoringSet H k).card : ℝ) =
          ∑ σ₀ ∈ img, ((extensionsToDelete G k v σ₀).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast
        exact Finset.sum_congr rfl fun σ₀ _ ↦ by rw [hfib_eq]
      rw [htot, Finset.mul_sum]
      calc ∑ σ₀ ∈ img.filter (fun σ₀ ↦ ¬ σ_thr ≤ (sc₀ σ₀ : ℝ)),
              (if σ_thr ≤ (sc₀ σ₀ : ℝ) then ((extensionsToDelete G k v σ₀).card : ℝ)
               else Real.exp (-(δ ^ 2 * ℓ / 2)) * ((extensionsToDelete G k v σ₀).card : ℝ))
          = ∑ σ₀ ∈ img.filter (fun σ₀ ↦ ¬ σ_thr ≤ (sc₀ σ₀ : ℝ)),
              Real.exp (-(δ ^ 2 * ℓ / 2)) * ((extensionsToDelete G k v σ₀).card : ℝ) :=
            Finset.sum_congr rfl fun σ₀ hσ₀ ↦ by simp [(mem_filter.mp hσ₀).2]
        _ ≤ ∑ σ₀ ∈ img, Real.exp (-(δ ^ 2 * ℓ / 2)) * ((extensionsToDelete G k v σ₀).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hbad_prob := exp_list_conc_bad_prob G hε0 hε1 hΔ htf hdeg hshort hcc v
  dsimp only at hbad_prob
  rw [uniformKColoringMeasure_real_setOf] at hbad_prob
  have hσ_vs_ℓ : δ ^ 2 * ℓ / 2 ≤ σ_thr := by
    have hℓsq : ℓ ^ 2 ≤ (Δ : ℝ) := by
      have : ℓ ^ 2 = (Δ : ℝ) ^ ε := by
        dsimp only [ℓ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΔpos.le]; congr 1; ring
      rw [this]; simpa using Real.rpow_le_rpow_of_exponent_le hΔge1 hε1.le
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hℓ_half : ℓ / 2 ≤ σ_thr := by
      dsimp only [σ_thr]; rw [div_le_div_iff₀ (by norm_num) hℓpos]
      nlinarith [show ℓ * ℓ = ℓ ^ 2 by ring]
    exact (by nlinarith [show δ ^ 2 ≤ 1 by nlinarith] : δ ^ 2 * ℓ / 2 ≤ ℓ / 2).trans hℓ_half
  rw [uniformKColoringMeasure_real_setOf]
  calc (((kColoringSet H k).filter E_low).card : ℝ) / ((kColoringSet H k).card : ℝ)
      ≤ ((F_bad.card : ℝ) + Real.exp (-(δ ^ 2 * ℓ / 2)) * ((kColoringSet H k).card : ℝ)) /
          ((kColoringSet H k).card : ℝ) := div_le_div_of_nonneg_right hsplit hHpos.le
    _ = (F_bad.card : ℝ) / ((kColoringSet H k).card : ℝ) + Real.exp (-(δ ^ 2 * ℓ / 2)) := by
        rw [add_div, mul_div_cancel_right₀ _ hHpos.ne']
    _ ≤ Real.exp (-σ_thr) + Real.exp (-(δ ^ 2 * ℓ / 2)) := by linarith
    _ ≤ 2 * Real.exp (-(δ ^ 2 * ℓ / 2)) := by
        linarith [Real.exp_le_exp.mpr (neg_le_neg hσ_vs_ℓ)]

/-- Exponential lower-tail concentration for list sizes (non-strict form): for every `ε ∈ (0, 1)`,
there exists `Δ₀` such that for all `Δ ≥ Δ₀` and `k` with `Δ ≤ (1 - ε) k ln k`, every finite
triangle-free graph `G` of maximum degree at most `Δ`, every `δ ∈ (0, 1)`, and every vertex `v`, a
uniformly random proper `k`-colouring `σ` of `G \ {v}` satisfies
`P(ℓ_σ(v) ≤ (1 - δ) Δ^(ε/2)) ≤ 2 exp (-δ^2 Δ^(ε/2) / 2)`. -/
theorem exp_list_conc (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v ≤ Δ) →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ v : V,
          (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
              {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤
                (1 - δ) * (Δ : ℝ) ^ (ε / 2)} ≤
            2 * Real.exp (-(δ ^ 2 * (Δ : ℝ) ^ (ε / 2) / 2)) := by
  obtain ⟨Δ₀, hΔ₀2, hthr⟩ := exists_threshold_exp_list_conc ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg δ hδ0 hδ1 v ↦ ?_⟩
  obtain ⟨_, h7, hcc⟩ := hthr Δ hΔ k hΔk
  exact exp_list_conc_quantitative hε0 hε1 (by omega) h7 hcc G htf hdeg hδ0 hδ1 v

/-- Exponential lower-tail concentration for list sizes (strict inequality form):
`P(ℓ_σ(v) < (1 - δ) Δ^(ε/2)) ≤ 2 exp (-δ^2 Δ^(ε/2) / 2)`. -/
theorem exp_list_conc_lt (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v : V, G.degree v ≤ Δ) →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ v : V,
          (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
              {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) <
                (1 - δ) * (Δ : ℝ) ^ (ε / 2)} ≤
            2 * Real.exp (-(δ ^ 2 * (Δ : ℝ) ^ (ε / 2) / 2)) := by
  obtain ⟨Δ₀, hconc⟩ := exp_list_conc ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg δ hδ0 hδ1 v ↦ ?_⟩
  have hle := hconc Δ hΔ k hΔk G htf hdeg hδ0 hδ1 v
  let P := uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k
  have hfin : P {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤
      (1 - δ) * (Δ : ℝ) ^ (ε / 2)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    dsimp only [P]; rw [uniformKColoringMeasure_def]
    by_cases hne : (kColoringSet (G.induce ({v}ᶜ : Set V)) k).Nonempty
    · have := isProbabilityMeasure_uniformOn
        (kColoringSet (G.induce ({v}ᶜ : Set V)) k).finite_toSet (Finset.coe_nonempty.mpr hne)
      exact measure_ne_top _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsub : {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) < (1 - δ) * (Δ : ℝ) ^ (ε / 2)} ⊆
      {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ (1 - δ) * (Δ : ℝ) ^ (ε / 2)} :=
    fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
  exact (measureReal_mono hsub hfin).trans hle

/-- Size-biasing lower-tail inequality: for any `k`-colourable finite graph `G` with
`ℓ * |C_k(G \ {v})| ≤ |C_k(G)|` (`ℓ > 0`) and any threshold `M ≥ 0`, the lower-tail probability
at `v` under the uniform `k`-colouring of `G` satisfies
`P_G(ℓ_τ(v) ≤ M) ≤ (M / ℓ) * P_{G \ {v}}(ℓ_σ(v) ≤ M)`. -/
theorem prob_availCountK_le_of_delete_card_ge {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (v : V) (hcol : G.Colorable k) {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 ≤ M)
    (hcard : ℓ * ((kColoringSet (G.induce ({v}ᶜ : Set V)) k).card : ℝ) ≤
      ((kColoringSet G k).card : ℝ)) :
    (uniformKColoringMeasure G k).real {τ | (availCountK G k τ v : ℝ) ≤ M} ≤
      (M / ℓ) * (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
        {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ M} := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let F_G := (kColoringSet G k).filter (fun τ ↦ (availCountK G k τ v : ℝ) ≤ M)
  let F_H := (kColoringSet H k).filter (fun σ ↦ (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ M)
  let res : (V → Fin k) → (({v}ᶜ : Set V) → Fin k) := fun τ u ↦ τ u.1
  have hmaps : ∀ τ ∈ F_G, res τ ∈ F_H := fun τ hτ ↦ by
    rw [mem_filter, mem_kColoringSet] at hτ
    refine mem_filter.mpr ⟨mem_kColoringSet.mpr fun _ _ hab ↦ hτ.1 hab, ?_⟩
    simpa only [res, availCountKOn_compl_singleton] using hτ.2
  have hnum : (F_G.card : ℝ) ≤ M * (F_H.card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast
    refine (Finset.sum_le_sum fun σ hσ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    have hfib : (F_G.filter (fun τ ↦ res τ = σ)).card ≤ availCountKOn G k ({v}ᶜ : Set V) σ v := by
      rw [availCountKOn_def]
      refine Finset.card_le_card_of_injOn (fun τ ↦ τ v) ?_ ?_
      · intro τ hτ; rw [Finset.mem_coe, mem_filter, mem_filter, mem_kColoringSet] at hτ
        exact Finset.mem_coe.mpr (mem_availColorsKOn.mpr fun u hu ↦ by
          rw [← hτ.2]; exact (hτ.1.1 hu).symm)
      · intro τ₁ h₁ τ₂ h₂ heq; rw [Finset.mem_coe, mem_filter] at h₁ h₂; funext w
        by_cases hw : w = v
        · exact hw ▸ heq
        · exact (congrFun h₁.2 ⟨w, hw⟩).trans (congrFun h₂.2 ⟨w, hw⟩).symm
    exact (by exact_mod_cast hfib : ((F_G.filter (fun τ ↦ res τ = σ)).card : ℝ) ≤
      (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ)).trans (mem_filter.mp hσ).2
  have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  have hHne : (kColoringSet H k).Nonempty := by
    obtain ⟨c, hc⟩ := kColoringSet_nonempty_iff.mpr hcol
    exact ⟨res c, mem_kColoringSet.mpr fun _ _ hab ↦ (mem_kColoringSet.mp hc) hab⟩
  have hHpos : (0 : ℝ) < ((kColoringSet H k).card : ℝ) := by exact_mod_cast hHne.card_pos
  rw [uniformKColoringMeasure_real_setOf, uniformKColoringMeasure_real_setOf,
    div_mul_div_comm, div_le_div_iff₀ hGpos (mul_pos hℓ hHpos)]
  calc (F_G.card : ℝ) * (ℓ * ((kColoringSet H k).card : ℝ))
      ≤ (M * (F_H.card : ℝ)) * (ℓ * ((kColoringSet H k).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hnum (mul_pos hℓ hHpos).le
    _ = M * (F_H.card : ℝ) * (ℓ * ((kColoringSet H k).card : ℝ)) := by ring
    _ ≤ M * (F_H.card : ℝ) * ((kColoringSet G k).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (mul_nonneg hM (Nat.cast_nonneg _))

/-- Full-graph lower-tail list concentration at threshold `Δ^(ε/2) / 2`: because the size-biasing
factor `M / ℓ = 1 / 2` cancels the prefactor `2`, under the uniform proper `k`-colouring of `G` we
have `P_G(ℓ_τ(v) ≤ Δ^(ε/2) / 2) ≤ exp (-Δ^(ε/2) / 8)`. -/
theorem exp_list_conc_full_graph_half (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∀ k : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ u : V, G.degree u ≤ Δ) →
        ∀ v : V,
          (uniformKColoringMeasure G k).real
              {τ | (availCountK G k τ v : ℝ) ≤ (Δ : ℝ) ^ (ε / 2) / 2} ≤
            Real.exp (-((Δ : ℝ) ^ (ε / 2) / 8)) := by
  obtain ⟨Δ₀, hΔ₀2, hthr⟩ := exists_threshold_exp_list_conc ε hε0 hε1
  refine ⟨Δ₀, fun Δ hΔ k hΔk V _ G _ htf hdeg v ↦ ?_⟩
  obtain ⟨_, h7, hcc⟩ := hthr Δ hΔ k hΔk
  have hΔ1 : 1 ≤ Δ := by omega
  let ℓ : ℝ := (Δ : ℝ) ^ (ε / 2)
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Δ by omega)) (ε / 2)
  have hshort : (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / ℓ ≤ ε * (k : ℝ) / 5 := by
    have hnn : 0 ≤ (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ := by positivity
    linarith [show 7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ =
        7 * ((Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ) by ring,
      show (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / ℓ = (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ by ring]
  obtain ⟨hcol, hcard⟩ := main_simp_card_ge hε0 hε1 hΔ1 hshort hcc G htf hdeg
  have hsb := prob_availCountK_le_of_delete_card_ge G k v hcol hℓpos (by positivity : 0 ≤ ℓ / 2)
    (hcard v)
  have hconc := exp_list_conc_quantitative hε0 hε1 hΔ1 h7 hcc G htf hdeg
    (δ := 1 / 2) (by norm_num) (by norm_num) v
  rw [show (1 - (1 / 2 : ℝ)) * ℓ = ℓ / 2 by ring,
    show (1 / 2 : ℝ) ^ 2 * ℓ / 2 = ℓ / 8 by ring] at hconc
  calc (uniformKColoringMeasure G k).real {τ | (availCountK G k τ v : ℝ) ≤ ℓ / 2}
      ≤ (ℓ / 2 / ℓ) * (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
          {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ ℓ / 2} := hsb
    _ = (1 / 2 : ℝ) * (uniformKColoringMeasure (G.induce ({v}ᶜ : Set V)) k).real
          {σ | (availCountKOn G k ({v}ᶜ : Set V) σ v : ℝ) ≤ ℓ / 2} := by
        rw [div_div, mul_comm 2 ℓ, ← div_div, div_self hℓpos.ne']
    _ ≤ (1 / 2 : ℝ) * (2 * Real.exp (-(ℓ / 8))) :=
        mul_le_mul_of_nonneg_left hconc (by norm_num)
    _ = Real.exp (-(ℓ / 8)) := by ring

end ExpListConcentration

/-! ### Sections 2.1.2 & 3.3: Local Recolouring in Triangle-Free Graphs (`thm:recol`) -/

section LocalRecoloring

private lemma recolor_neighbors_avoid {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (htf : G.CliqueFree 3) (v : V) (τ : G.Coloring (Fin k))
    (hge : ∀ u : V, G.Adj v u → 2 ≤ availCountK G k τ u) (j : Fin k) (S : Finset V)
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∃ τ' : G.Coloring (Fin k),
      (G.recoloringGraph (Fin k)).Reachable τ τ' ∧
      (∀ w : V, w ∉ S → τ' w = τ w) ∧ (∀ u ∈ S, τ' u ≠ j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨τ, SimpleGraph.Reachable.refl τ, fun _ _ ↦ rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert u S' huS ih =>
    obtain ⟨τ₁, hreach₁, hout₁, havoid₁⟩ := ih (fun w hw ↦ hS w (mem_insert_of_mem hw))
    have huv : G.Adj v u := hS u (mem_insert_self u S')
    have herase_ne : ((availColorsK G k τ u).erase j).Nonempty := by
      rw [← Finset.card_pos]
      have hcard := Finset.pred_card_le_card_erase (s := availColorsK G k τ u) (a := j)
      have h2 := hge u huv; rw [availCountK_def] at h2; omega
    obtain ⟨c, hc⟩ := herase_ne
    obtain ⟨hc_ne, hc_av⟩ := Finset.mem_erase.mp hc
    rw [mem_availColorsK] at hc_av
    have hvalid : ∀ w : V, G.Adj u w → τ₁ w ≠ c := fun w huw ↦ by
      have hwS' : w ∉ S' := fun hwS' ↦
        G.isIndepSet_neighborSet_of_triangleFree htf v huv (hS w (mem_insert_of_mem hwS'))
          (G.ne_of_adj huw) huw
      rw [hout₁ w hwS']; exact hc_av w huw
    let τ₂ : G.Coloring (Fin k) := τ₁.recolorVertex u c hvalid
    have hstep : (G.recoloringGraph (Fin k)).Reachable τ₁ τ₂ := by
      dsimp only [τ₂]
      by_cases hceq : c = τ₁ u
      · rw [SimpleGraph.Coloring.recolorVertex_eq_self τ₁ u hvalid hceq]
      · exact (τ₁.recolorVertex_adj_of_ne u hvalid hceq).reachable
    refine ⟨τ₂, hreach₁.trans hstep, ?_, ?_⟩
    · intro w hw
      rw [τ₁.recolorVertex_of_ne u c hvalid (fun h ↦ hw (by subst h; exact mem_insert_self _ _)),
        hout₁ w (fun h ↦ hw (mem_insert_of_mem h))]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS'
      · rw [τ₁.recolorVertex_self w c hvalid]; exact hc_ne
      · rw [τ₁.recolorVertex_of_ne u c hvalid (fun h ↦ huS (h ▸ hwS'))]; exact havoid₁ w hwS'

/-- Deterministic local recolouring lemma: in a triangle-free graph `G`, if every neighbour `u`
of `v` has at least `2` available colours in `τ`, then `v` can be recoloured to any colour
`j ∈ Fin k` by sequentially recolouring its neighbours (an independent set) and then `v`; hence `v`
is both `(deg_G(v) + 1)`-loose and `1`-thawed in `τ`. -/
theorem isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (htf : G.CliqueFree 3)
    (v : V) (τ : G.Coloring (Fin k))
    (hge : ∀ u : V, G.Adj v u → 2 ≤ availCountK G k τ u) :
    IsLoose G k (G.degree v + 1) v τ ∧ IsThawed G k 1 v τ := by
  classical
  have htarget : ∀ j : Fin k, ∃ σ : G.Coloring (Fin k),
      hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ G.degree v + 1 ∧
      SameCluster G k 1 τ σ ∧ σ v = j := fun j ↦ by
    obtain ⟨τ', hreach', hout', havoid'⟩ := recolor_neighbors_avoid G htf v τ hge j
      (G.neighborFinset v) (fun u hu ↦ (SimpleGraph.mem_neighborFinset G v u).mp hu)
    have hvalid : ∀ u : V, G.Adj v u → τ' u ≠ j :=
      fun u huv ↦ havoid' u ((SimpleGraph.mem_neighborFinset G v u).mpr huv)
    let σ : G.Coloring (Fin k) := τ'.recolorVertex v j hvalid
    have hstep : (G.recoloringGraph (Fin k)).Reachable τ' σ := by
      dsimp only [σ]
      by_cases hjeq : j = τ' v
      · rw [SimpleGraph.Coloring.recolorVertex_eq_self τ' v hvalid hjeq]
      · exact (τ'.recolorVertex_adj_of_ne v hvalid hjeq).reachable
    have hdist : hammingDist (τ : V → Fin k) (σ : V → Fin k) ≤ G.degree v + 1 := by
      rw [hammingDist, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : Finset.univ.filter (fun w : V ↦ τ w ≠ σ w) ⊆ insert v (G.neighborFinset v) := by
        intro w hw; rw [mem_filter] at hw
        by_cases hwv : w = v
        · subst hwv; exact mem_insert_self _ _
        · by_contra hnot; apply hw.2
          rw [τ'.recolorVertex_of_ne v j hvalid hwv, hout' w (fun h ↦ hnot (mem_insert_of_mem h))]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le v (G.neighborFinset v))
    refine ⟨σ, hdist, ?_, τ'.recolorVertex_self v j hvalid⟩
    rw [sameCluster_iff, distanceColoringGraph_one_eq]; exact hreach'.trans hstep
  rw [isLoose_iff, isThawed_iff]
  exact ⟨fun j ↦ let ⟨σ, hd, _, hσ⟩ := htarget j; ⟨σ, hd, hσ⟩,
    fun j ↦ let ⟨σ, _, hsc, hσ⟩ := htarget j; ⟨σ, hsc, hσ⟩⟩

private lemma colorable_of_degree_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v + 1 ≤ k) : G.Colorable k := by
  obtain ⟨c, hc_mem, hc_adj⟩ := isListColorable_of_deg_lt_card
    (by simpa [Finset.card_range] using hdeg : ∀ v : V, G.degree v + 1 ≤ (Finset.range k).card)
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c v, Finset.mem_range.mp (hc_mem v)⟩)
    fun huw heq ↦ hc_adj huw (congrArg Fin.val heq)⟩

private lemma availCountK_ge_sub_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (σ : V → Fin k) (v : V) :
    k - G.degree v ≤ availCountK G k σ v := by
  classical
  rw [availCountK_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : Finset.univ \ (G.neighborFinset v).image σ ⊆ availColorsK G k σ v := fun x hx ↦ by
    simp only [mem_sdiff, mem_univ, true_and, mem_image, SimpleGraph.mem_neighborFinset, not_exists,
      not_and, mem_availColorsK] at hx ⊢; exact hx
  calc k - (G.neighborFinset v).card
      ≤ (Finset.univ : Finset (Fin k)).card - ((G.neighborFinset v).image σ).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le_sub_left Finset.card_image_le k
    _ ≤ (Finset.univ \ (G.neighborFinset v).image σ).card := Finset.le_card_sdiff _ _
    _ ≤ (availColorsK G k σ v).card := Finset.card_le_card hsub

private lemma triangle_free_loose_and_thawed_of_deg_add_two_le (ε : ℝ) (k Δ : ℕ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hdeg : ∀ u : V, G.degree u ≤ Δ) (hΔk : Δ + 2 ≤ k) :
    G.Colorable k ∧
      ∀ v : V, 1 - Real.exp (-((Δ : ℝ) ^ (ε / 3))) ≤
        (uniformKColoringMeasure G k).real
          {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
            IsLoose G k (Δ + 1) v τ ∧ IsThawed G k 1 v τ} := by
  classical
  have hcol : G.Colorable k := colorable_of_degree_lt G fun u ↦ by have := hdeg u; omega
  refine ⟨hcol, fun v ↦ ?_⟩
  have hGpos : (0 : ℝ) < ((kColoringSet G k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  have hall : (kColoringSet G k).filter
      (fun σ ↦ ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
        IsLoose G k (Δ + 1) v τ ∧ IsThawed G k 1 v τ) = kColoringSet G k := by
    rw [Finset.filter_eq_self]
    intro σ hσ
    let τ : G.Coloring (Fin k) := (coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩
    have hτ_coe : (τ : V → Fin k) = σ := funext fun w ↦
      coloringEquivKColoringSet_symm_apply G k ⟨σ, hσ⟩ w
    have hge : ∀ u : V, G.Adj v u → 2 ≤ availCountK G k τ u := fun u _ ↦ by
      have := availCountK_ge_sub_degree G k τ u; have := hdeg u; omega
    obtain ⟨hloose, hthawed⟩ :=
      isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two G htf v τ hge
    exact ⟨τ, hτ_coe, hloose.mono (Nat.add_le_add_right (hdeg v) 1), hthawed⟩
  rw [uniformKColoringMeasure_real_setOf, hall, div_self hGpos.ne']
  linarith [Real.exp_pos (-((Δ : ℝ) ^ (ε / 3)))]

private lemma mul_exp_neg_div_eight_le_exp_neg_rpow_third {ε : ℝ} (hε0 : 0 < ε) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (h1 : (16 : ℝ) ^ (6 / ε) ≤ (Δ : ℝ)) (h2 : (64 / ε) ^ (4 / ε) ≤ (Δ : ℝ)) :
    (Δ : ℝ) * Real.exp (-((Δ : ℝ) ^ (ε / 2) / 8)) ≤ Real.exp (-((Δ : ℝ) ^ (ε / 3))) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hterm1 : (Δ : ℝ) ^ (ε / 3) ≤ (Δ : ℝ) ^ (ε / 2) / 16 := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1
      (by positivity : (0 : ℝ) ≤ ε / 6)
    rw [← Real.rpow_mul (by norm_num), show 6 / ε * (ε / 6) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at hpow
    have hmul : (Δ : ℝ) ^ (ε / 6) * (Δ : ℝ) ^ (ε / 3) = (Δ : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hΔpos]; congr 1; ring
    nlinarith [Real.rpow_pos_of_pos hΔpos (ε / 3)]
  have hterm2 : Real.log (Δ : ℝ) ≤ (Δ : ℝ) ^ (ε / 2) / 16 := by
    have hlog : Real.log (Δ : ℝ) ≤ (4 / ε) * (Δ : ℝ) ^ (ε / 4) := by
      have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hΔpos (ε / 4))
      rw [Real.log_rpow hΔpos] at h0
      have hdiv : Real.log (Δ : ℝ) ≤ (Δ : ℝ) ^ (ε / 4) / (ε / 4) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < ε / 4)).mpr (by linarith)
      rwa [div_eq_mul_inv, inv_div, mul_comm] at hdiv
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2
      (by positivity : (0 : ℝ) ≤ ε / 4)
    rw [← Real.rpow_mul (by positivity), show 4 / ε * (ε / 4) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at hpow
    have hmul : (Δ : ℝ) ^ (ε / 4) * (Δ : ℝ) ^ (ε / 4) = (Δ : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hΔpos]; congr 1; ring
    have h64 : (64 / ε) * (Δ : ℝ) ^ (ε / 4) ≤ (Δ : ℝ) ^ (ε / 2) :=
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hΔpos.le _)).trans_eq hmul
    linarith [show (4 / ε) * (Δ : ℝ) ^ (ε / 4) = ((64 / ε) * (Δ : ℝ) ^ (ε / 4)) / 16 by ring]
  calc (Δ : ℝ) * Real.exp (-((Δ : ℝ) ^ (ε / 2) / 8))
      = Real.exp (Real.log (Δ : ℝ)) * Real.exp (-((Δ : ℝ) ^ (ε / 2) / 8)) := by
        rw [Real.exp_log hΔpos]
    _ = Real.exp (Real.log (Δ : ℝ) - (Δ : ℝ) ^ (ε / 2) / 8) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
    _ ≤ Real.exp (-((Δ : ℝ) ^ (ε / 3))) := Real.exp_le_exp.mpr (by linarith)

/-- Local recolouring theorem for triangle-free graphs: for every `ε > 0`, there exists `k₀` such
that for all `k ≥ k₀` and `Δ ≤ (1 - ε) k ln k`, every finite triangle-free graph `G` of maximum
degree at most `Δ` is `k`-colourable and for every vertex `v`, under the uniformly random proper
`k`-colouring `σ` of `G`, `v` is simultaneously `(Δ + 1)`-loose and `1`-thawed with probability at
least `1 - exp (-Δ^(ε/3))`. -/
theorem triangle_free_loose_and_thawed (ε : ℝ) (hε0 : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Δ : ℕ, (Δ : ℝ) ≤ (1 - ε) * (k : ℝ) * Real.log (k : ℝ) →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ u : V, G.degree u ≤ Δ) →
        G.Colorable k ∧
          ∀ v : V,
            1 - Real.exp (-((Δ : ℝ) ^ (ε / 3))) ≤
              (uniformKColoringMeasure G k).real
                {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
                  IsLoose G k (Δ + 1) v τ ∧ IsThawed G k 1 v τ} := by
  classical
  by_cases hε1 : ε < 1
  · obtain ⟨Δ₀, hΔ₀2, hthr⟩ := exists_threshold_exp_list_conc ε hε0 hε1
    obtain ⟨Δ_half, hhalf⟩ := exp_list_conc_full_graph_half ε hε0 hε1
    let Δ_thr : ℕ := max (max Δ₀ Δ_half)
      (max (Nat.ceil ((4 : ℝ) ^ (2 / ε)))
        (max (Nat.ceil ((16 : ℝ) ^ (6 / ε))) (Nat.ceil ((64 / ε) ^ (4 / ε)))))
    refine ⟨max 3 (Δ_thr + 1), fun k hk Δ hΔk V _ G _ htf hdeg ↦ ?_⟩
    by_cases hsmall : Δ + 2 ≤ k
    · exact triangle_free_loose_and_thawed_of_deg_add_two_le ε k Δ G htf hdeg hsmall
    · have hΔ_ge_thr : Δ_thr ≤ Δ := by omega
      have hΔ_ge_Δ₀ : Δ₀ ≤ Δ := ((le_max_left Δ₀ Δ_half).trans (le_max_left _ _)).trans hΔ_ge_thr
      have hΔ_ge_half : Δ_half ≤ Δ :=
        ((le_max_right Δ₀ Δ_half).trans (le_max_left _ _)).trans hΔ_ge_thr
      have hΔ1 : 1 ≤ Δ := by omega
      obtain ⟨_, h7, hcc⟩ := hthr Δ hΔ_ge_Δ₀ k hΔk
      let ℓ : ℝ := (Δ : ℝ) ^ (ε / 2)
      have hshort : (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / ℓ ≤ ε * (k : ℝ) / 5 := by
        have hnn : 0 ≤ (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ := by positivity
        linarith [show 7 * (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ =
            7 * ((Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ) by ring,
          show (Δ : ℝ) * (Nat.ceil (5 / ε) : ℝ) / ℓ = (Nat.ceil (5 / ε) : ℝ) * (Δ : ℝ) / ℓ by ring]
      have hcol : G.Colorable k := (main_simp_card_ge hε0 hε1 hΔ1 hshort hcc G htf hdeg).1
      have hPprob : IsProbabilityMeasure (uniformKColoringMeasure G k) :=
        isProbabilityMeasure_uniformKColoringMeasure hcol
      refine ⟨hcol, fun v ↦ ?_⟩
      have h4le : (4 : ℝ) ≤ ℓ := by
        have hceil : (4 : ℝ) ^ (2 / ε) ≤ (Δ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((4 : ℝ) ^ (2 / ε)) ≤ Δ by omega))
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil
          (by positivity : (0 : ℝ) ≤ ε / 2)
        rwa [← Real.rpow_mul (by norm_num), show 2 / ε * (ε / 2) = 1 by field_simp [hε0.ne'],
          Real.rpow_one] at hpow
      have h16le : (16 : ℝ) ^ (6 / ε) ≤ (Δ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((16 : ℝ) ^ (6 / ε)) ≤ Δ by omega))
      have h64le : (64 / ε) ^ (4 / ε) ≤ (Δ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((64 / ε) ^ (4 / ε)) ≤ Δ by omega))
      let P := uniformKColoringMeasure G k
      let Good : Set (V → Fin k) :=
        {σ | ∃ τ : G.Coloring (Fin k), (τ : V → Fin k) = σ ∧
          IsLoose G k (Δ + 1) v τ ∧ IsThawed G k 1 v τ}
      let Bad : Set (V → Fin k) :=
        ⋃ u ∈ G.neighborFinset v, {σ : V → Fin k | (availCountK G k σ u : ℝ) ≤ ℓ / 2}
      have hBad_le : P.real Bad ≤ Real.exp (-((Δ : ℝ) ^ (ε / 3))) := by
        calc P.real Bad
            ≤ ∑ u ∈ G.neighborFinset v,
                P.real {σ : V → Fin k | (availCountK G k σ u : ℝ) ≤ ℓ / 2} :=
              measureReal_biUnion_finset_le (G.neighborFinset v) _
          _ ≤ ∑ _u ∈ G.neighborFinset v, Real.exp (-(ℓ / 8)) :=
              Finset.sum_le_sum fun u _ ↦ hhalf Δ hΔ_ge_half k hΔk G htf hdeg u
          _ = (G.degree v : ℝ) * Real.exp (-(ℓ / 8)) := by
              rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ (Δ : ℝ) * Real.exp (-(ℓ / 8)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (Real.exp_nonneg _)
          _ ≤ Real.exp (-((Δ : ℝ) ^ (ε / 3))) :=
              mul_exp_neg_div_eight_le_exp_neg_rpow_third hε0 hΔ1 h16le h64le
      have hcover : (kColoringSet G k : Set (V → Fin k)) ⊆ Good ∪ Bad := fun σ hσ ↦ by
        by_cases hbad : σ ∈ Bad
        · exact Or.inr hbad
        · left
          let τ : G.Coloring (Fin k) := (coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩
          have hτ_coe : (τ : V → Fin k) = σ := funext fun w ↦
            coloringEquivKColoringSet_symm_apply G k ⟨σ, hσ⟩ w
          have hge : ∀ u : V, G.Adj v u → 2 ≤ availCountK G k τ u := fun u huv ↦ by
            have hnot : ¬ (availCountK G k σ u : ℝ) ≤ ℓ / 2 := fun hle ↦
              hbad (Set.mem_biUnion ((SimpleGraph.mem_neighborFinset G v u).mpr huv) hle)
            have hgt : (2 : ℝ) < (availCountK G k σ u : ℝ) := by linarith [not_le.mp hnot]
            have hnat : (2 : ℕ) < availCountK G k σ u := by exact_mod_cast hgt
            rw [hτ_coe]; exact Nat.le_of_lt hnat
          obtain ⟨hloose, hthawed⟩ :=
            isLoose_and_isThawed_of_forall_neighbor_availCountK_ge_two G htf v τ hge
          exact ⟨τ, hτ_coe, hloose.mono (Nat.add_le_add_right (hdeg v) 1), hthawed⟩
      have h1_le : (1 : ℝ) ≤ P.real Good + P.real Bad := by
        have hsupp : P.real (kColoringSet G k : Set (V → Fin k)) = 1 := by
          dsimp only [P]
          rw [uniformKColoringMeasure_def, measureReal_def,
            uniformOn_self (kColoringSet G k).finite_toSet
              (Finset.coe_nonempty.mpr (kColoringSet_nonempty_iff.mpr hcol))]
          simp
        calc (1 : ℝ) = P.real (kColoringSet G k : Set (V → Fin k)) := hsupp.symm
          _ ≤ P.real (Good ∪ Bad) := measureReal_mono hcover (measure_ne_top P _)
          _ ≤ P.real Good + P.real Bad := measureReal_union_le Good Bad
      linarith
  · refine ⟨3, fun k hk Δ hΔk V _ G _ htf hdeg ↦ ?_⟩
    have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hΔle0 : (Δ : ℝ) ≤ 0 := hΔk.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)) (Real.log_pos hkgt1).le)
    have hΔ0 : Δ = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hΔle0)
    exact triangle_free_loose_and_thawed_of_deg_add_two_le ε k Δ G htf hdeg (by omega)

end LocalRecoloring

end Papers.arxiv_2303_15367
