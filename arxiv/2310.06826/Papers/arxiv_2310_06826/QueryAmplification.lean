module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.EntropyAndDensity
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Second-Moment Non-Vacuity, Query Amplification, and Yao Averaging (`arXiv:2310.06826`)

1-round second-moment lower bounds, parallel disjoint-block query amplification, and Yao
averaging under standard Lean axioms for Endre Csóka and András Pongrácz, *Finding cliques and
dense subgraphs using edge queries* (`ECs_AP_cliques.tex`,
`arXiv:2310.06826`, DOI: `10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.delta_div_four_le_alphaStarClique`,
  `Papers.arxiv_2310_06826.achievesDense_of_pos_of_lt_delta_div_four`,
  `Papers.arxiv_2310_06826.delta_div_four_le_alphaStarDense`:
  non-vacuity `δ / 4 ≤ α_⋆` via an explicit 1-round clique-finding algorithm.
- `Papers.arxiv_2310_06826.sSup_achievesCliqueProbHalf_eq_alphaStarClique`,
  `Papers.arxiv_2310_06826.sSup_achievesDenseProbHalf_eq_alphaStarDense`:
  equivalence between high-probability and probability-`1 / 2` achievability thresholds.
- `Papers.arxiv_2310_06826.exists_det_alg_ge_prod_prob`:
  Yao averaging from randomized edge-query algorithms to deterministic ones.

## Source correspondence

- Section 1, lines 295–308: 1-round non-vacuity (`δ / 4 ≤ α_⋆`).
- Final Remark, lines 1013–1021: equivalence between succeeding with high probability and
  succeeding with probability at least `1 / 2` via partitioning `G(n, 1 / 2)` into `⌊log₂ n⌋`
  disjoint vertex subsets of size `⌊n / ⌊log₂ n⌋⌋`, plus Yao averaging for randomized algorithms.
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory ProbabilityTheory SimpleGraph Filter
open scoped Topology

/-! ### 1-Round Second-Moment Non-Vacuity (`δ / 4 ≤ α_⋆`) -/

private def cliqueGraph {m : ℕ} (T : Finset (Fin m)) : SimpleGraph (Fin m) where
  Adj u v := u ∈ T ∧ v ∈ T ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h rfl⟩

private lemma cliqueGraph_le_iff_isClique {m : ℕ} (T : Finset (Fin m)) (G : SimpleGraph (Fin m)) :
    cliqueGraph T ≤ G ↔ G.IsClique (T : Set (Fin m)) :=
  ⟨fun h _ hu _ hv huv ↦ h ⟨hu, hv, huv⟩, fun h _ _ ⟨hu, hv, huv⟩ ↦ h hu hv huv⟩

private lemma cliqueGraph_edgeSet_ncard {m : ℕ} (T : Finset (Fin m)) :
    (cliqueGraph T).edgeSet.ncard = T.card.choose 2 := by
  classical
  have hbij : (cliqueGraph T).edgeFinset =
      (⊤ : SimpleGraph ↥(T : Set (Fin m))).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e; simp only [mem_edgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, cliqueGraph]
    refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨s((⟨u, hu⟩ : ↥(T : Set (Fin m))), ⟨v, hv⟩),
      by rw [mem_edgeSet, top_adj]; exact fun h ↦ huv (congrArg Subtype.val h), rfl⟩, ?_⟩
    rintro ⟨z, hz, heq⟩; induction z using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, top_adj] at hz
    have hab : (a : Fin m) ≠ (b : Fin m) := Subtype.coe_ne_coe.mpr hz
    change s(a.1, b.1) = s(u, v) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a.2, b.2, hab⟩
    · exact ⟨b.2, a.2, hab.symm⟩
  have hcard : Fintype.card ↥(T : Set (Fin m)) = T.card := Fintype.card_coe T
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hbij, Finset.card_map,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard]

private lemma cliqueGraph_sup_edgeSet_ncard {m : ℕ} (A B : Finset (Fin m)) :
    (cliqueGraph A ⊔ cliqueGraph B).edgeSet.ncard =
      A.card.choose 2 + B.card.choose 2 - (A ∩ B).card.choose 2 := by
  have hinf : cliqueGraph A ⊓ cliqueGraph B = cliqueGraph (A ∩ B) := by
    ext u v; simp only [inf_adj, cliqueGraph, Finset.mem_inter]; tauto
  have hu := Set.ncard_union_add_ncard_inter
    (cliqueGraph A).edgeSet (cliqueGraph B).edgeSet (Set.toFinite _) (Set.toFinite _)
  rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf, hinf,
    cliqueGraph_edgeSet_ncard A, cliqueGraph_edgeSet_ncard B,
    cliqueGraph_edgeSet_ncard (A ∩ B)] at hu
  omega

private lemma factorial_mul_pow_le {a r : ℕ} : a.factorial * a ^ r ≤ (a + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc a.factorial * a ^ (r + 1) = a.factorial * a ^ r * a := by rw [pow_succ]; ring
        _ ≤ (a + r).factorial * (a + r + 1) := Nat.mul_le_mul ih (by omega)
        _ = (a + (r + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ]; ring

private lemma factorial_add_le_mul_pow {a r : ℕ} :
    (a + r).factorial ≤ a.factorial * (a + r) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.add_succ, Nat.factorial_succ]
      calc (a + r + 1) * (a + r).factorial ≤ (a + r + 1) * (a.factorial * (a + r) ^ r) :=
            Nat.mul_le_mul_left _ ih
        _ ≤ (a + r + 1) * (a.factorial * (a + r + 1) ^ r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) r))
        _ = a.factorial * (a + r + 1) ^ (r + 1) := by rw [pow_succ]; ring

private lemma choose_mul_choose_sub_bound {m k r : ℕ} (hr : r ≤ k) (hkm : k ≤ m) :
    k.choose r * m.choose (k - r) * (m - k) ^ r ≤ m.choose k * (k ^ 2) ^ r := by
  have hf1 : (m - k).factorial * (m - k) ^ r ≤ (m - (k - r)).factorial :=
    (by omega : m - (k - r) = m - k + r) ▸ factorial_mul_pow_le
  have hf2 : k.factorial ≤ (k - r).factorial * k ^ r := by
    simpa only [show k - r + r = k by omega] using factorial_add_le_mul_pow (a := k - r) (r := r)
  have hid1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - r ≤ m)
  have hid2 := Nat.choose_mul_factorial_mul_factorial hkm
  have hm_bd : m.choose (k - r) * (m - k) ^ r ≤ m.choose k * k ^ r := by
    refine Nat.le_of_mul_le_mul_right ?_
      (by positivity : 0 < (k - r).factorial * (m - k).factorial)
    calc m.choose (k - r) * (m - k) ^ r * ((k - r).factorial * (m - k).factorial)
        = m.choose (k - r) * (k - r).factorial * ((m - k).factorial * (m - k) ^ r) := by ring
      _ ≤ m.choose (k - r) * (k - r).factorial * (m - (k - r)).factorial :=
          Nat.mul_le_mul_left _ hf1
      _ = m.choose k * k.factorial * (m - k).factorial := by rw [hid1, hid2]
      _ ≤ m.choose k * ((k - r).factorial * k ^ r) * (m - k).factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf2)
      _ = m.choose k * k ^ r * ((k - r).factorial * (m - k).factorial) := by ring
  calc k.choose r * m.choose (k - r) * (m - k) ^ r
      = k.choose r * (m.choose (k - r) * (m - k) ^ r) := by ring
    _ ≤ k ^ r * (m.choose k * k ^ r) := Nat.mul_le_mul (Nat.choose_le_pow k r) hm_bd
    _ = m.choose k * (k ^ 2) ^ r := by rw [← pow_mul]; ring

private lemma erdosRenyiHalf_real_exists_clique_ge {m k : ℕ} (hk2 : 2 ≤ k) (hmk : 2 * k ≤ m)
    (hq1 : (k : ℝ) ^ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) / ((m - k : ℕ) : ℝ) ≤ 1) :
    1 / (1 + (k : ℝ) * ((k : ℝ) ^ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) / ((m - k : ℕ) : ℝ))) ≤
      (erdosRenyiHalf m).real {G : SimpleGraph (Fin m) |
        ∃ A : Finset (Fin m), A.card = k ∧ G.IsClique (A : Set (Fin m))} := by
  classical
  let Pk : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  have hk_le_m : k ≤ m := by omega
  have hPk_card : Pk.card = m.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let Z : SimpleGraph (Fin m) → ℝ :=
    fun G ↦ ((Pk.filter fun A : Finset (Fin m) ↦ G.IsClique (A : Set (Fin m))).card : ℝ)
  let Efin : Finset (SimpleGraph (Fin m)) := Finset.univ.filter fun G ↦ 0 < Z G
  have hsum_Z_eq : ∑ G : SimpleGraph (Fin m), Z G = ∑ G ∈ Efin, 1 * Z G := by
    rw [← Finset.sum_subset (Finset.subset_univ Efin)]
    · exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
    · intro G _ hG; simp only [Efin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hG
      exact le_antisymm hG (Nat.cast_nonneg _)
  have hcs : (∑ G : SimpleGraph (Fin m), Z G) ^ 2 ≤
      (Efin.card : ℝ) * ∑ G : SimpleGraph (Fin m), Z G ^ 2 := by
    calc (∑ G, Z G) ^ 2 = (∑ G ∈ Efin, 1 * Z G) ^ 2 := by rw [hsum_Z_eq]
      _ ≤ (∑ _ ∈ Efin, (1 : ℝ) ^ 2) * ∑ G ∈ Efin, Z G ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Efin _ _
      _ ≤ (Efin.card : ℝ) * ∑ G, Z G ^ 2 := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hprob_single : ∀ A ∈ Pk,
      (erdosRenyiHalf m).real {G | G.IsClique (A : Set (Fin m))} = (1 / 2 : ℝ) ^ (k.choose 2) := by
    intro A hA
    have hset : {G : SimpleGraph (Fin m) | G.IsClique (A : Set (Fin m))} =
        {G | cliqueGraph A ≤ G} := by
      ext G; exact (cliqueGraph_le_iff_isClique A G).symm
    rw [hset, SimpleGraph.binomialRandom_real_le halfProb (Set.toFinite _), coe_halfProb,
      cliqueGraph_edgeSet_ncard, (Finset.mem_powersetCard.mp hA).2]
  have hprob_pair : ∀ A ∈ Pk, ∀ B ∈ Pk,
      (erdosRenyiHalf m).real
          {G | G.IsClique (A : Set (Fin m)) ∧ G.IsClique (B : Set (Fin m))} =
        (1 / 2 : ℝ) ^ (2 * k.choose 2) * (2 : ℝ) ^ ((A ∩ B).card.choose 2) := by
    intro A hA B hB
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hBc := (Finset.mem_powersetCard.mp hB).2
    have hset : {G : SimpleGraph (Fin m) |
        G.IsClique (A : Set (Fin m)) ∧ G.IsClique (B : Set (Fin m))} =
        {G | cliqueGraph A ⊔ cliqueGraph B ≤ G} := by
      ext G; exact ⟨fun ⟨h1, h2⟩ ↦ sup_le ((cliqueGraph_le_iff_isClique A G).mpr h1)
        ((cliqueGraph_le_iff_isClique B G).mpr h2), fun h ↦
        ⟨(cliqueGraph_le_iff_isClique A G).mp (le_sup_left.trans h),
          (cliqueGraph_le_iff_isClique B G).mp (le_sup_right.trans h)⟩⟩
    rw [hset, SimpleGraph.binomialRandom_real_le halfProb (Set.toFinite _), coe_halfProb,
      cliqueGraph_sup_edgeSet_ncard, hAc, hBc, ← two_mul]
    have hle : (A ∩ B).card.choose 2 ≤ 2 * k.choose 2 :=
      le_trans (Nat.choose_le_choose 2 (hAc ▸ Finset.card_le_card Finset.inter_subset_left))
        (by omega)
    rw [show (1 / 2 : ℝ) ^ (2 * k.choose 2) =
      (1 / 2 : ℝ) ^ (2 * k.choose 2 - (A ∩ B).card.choose 2) *
        (1 / 2 : ℝ) ^ ((A ∩ B).card.choose 2) by rw [← pow_add, Nat.sub_add_cancel hle],
      mul_assoc,
      show (1 / 2 : ℝ) ^ ((A ∩ B).card.choose 2) * (2 : ℝ) ^ ((A ∩ B).card.choose 2) = 1
        by rw [← mul_pow]; norm_num,
      mul_one]
  let M1 : ℝ := (∑ G : SimpleGraph (Fin m), Z G) / (2 : ℝ) ^ (m.choose 2)
  let M2 : ℝ := (∑ G : SimpleGraph (Fin m), Z G ^ 2) / (2 : ℝ) ^ (m.choose 2)
  have hM1 : M1 = (m.choose k : ℝ) * (1 / 2 : ℝ) ^ (k.choose 2) := by
    have hZ_sum : ∑ G : SimpleGraph (Fin m), Z G =
        ∑ A ∈ Pk, ({G : SimpleGraph (Fin m) | G.IsClique (A : Set (Fin m))}.ncard : ℝ) := by
      simp only [Z, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hc : (∑ x : SimpleGraph (Fin m), if x.IsClique (A : Set (Fin m)) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun x : SimpleGraph (Fin m) ↦
            x.IsClique (A : Set (Fin m))).card : ℝ) := by
        rw [Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hc]; norm_cast; rw [← Set.ncard_coe_finset]; congr 1; ext G; simp
    change (∑ G : SimpleGraph (Fin m), Z G) / (2 : ℝ) ^ (m.choose 2) = _
    rw [hZ_sum, Finset.sum_div]; simp only [← erdosRenyiHalf_real_apply]
    rw [Finset.sum_congr rfl hprob_single, Finset.sum_const, hPk_card, nsmul_eq_mul]
  have hM2 : M2 = (1 / 2 : ℝ) ^ (2 * k.choose 2) *
      ∑ A ∈ Pk, ∑ B ∈ Pk, (2 : ℝ) ^ ((A ∩ B).card.choose 2) := by
    have hZ2_sum : ∑ G : SimpleGraph (Fin m), Z G ^ 2 = ∑ A ∈ Pk, ∑ B ∈ Pk,
        ({G : SimpleGraph (Fin m) |
          G.IsClique (A : Set (Fin m)) ∧ G.IsClique (B : Set (Fin m))}.ncard : ℝ) := by
      have hsq : ∀ G : SimpleGraph (Fin m), Z G ^ 2 = ∑ A ∈ Pk, ∑ B ∈ Pk,
          if G.IsClique (A : Set (Fin m)) ∧ G.IsClique (B : Set (Fin m)) then
            (1 : ℝ) else 0 := fun G ↦ by
        simp only [Z, sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs <;> simp_all
      simp only [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hc : (∑ x : SimpleGraph (Fin m),
          if x.IsClique (A : Set (Fin m)) ∧ x.IsClique (B : Set (Fin m)) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun x : SimpleGraph (Fin m) ↦
            x.IsClique (A : Set (Fin m)) ∧ x.IsClique (B : Set (Fin m))).card : ℝ) := by
        rw [Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hc]; norm_cast; rw [← Set.ncard_coe_finset]; congr 1; ext G; simp
    change (∑ G : SimpleGraph (Fin m), Z G ^ 2) / (2 : ℝ) ^ (m.choose 2) = _
    rw [hZ2_sum, Finset.sum_div]; simp only [Finset.sum_div, ← erdosRenyiHalf_real_apply]
    rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hprob_pair A hA B hB]
    simp only [← Finset.mul_sum]
  let q : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) / ((m - k : ℕ) : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hinner_bound : ∀ A ∈ Pk,
      (∑ B ∈ Pk, (2 : ℝ) ^ ((A ∩ B).card.choose 2)) ≤ (m.choose k : ℝ) * (1 + (k : ℝ) * q) := by
    intro A hA
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hlow : (∑ B ∈ Pk.filter (fun B ↦ (A ∩ B).card < 2),
        (2 : ℝ) ^ ((A ∩ B).card.choose 2)) ≤ (m.choose k : ℝ) := by
      rw [Finset.sum_congr rfl (fun B hB ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_filter.mp hB).2, pow_zero]),
        Finset.sum_const, nsmul_eq_mul, mul_one, ← hPk_card]
      exact_mod_cast Finset.card_filter_le _ _
    have hpart : Pk.filter (fun B ↦ ¬ (A ∩ B).card < 2) =
        (Finset.Icc 2 k).biUnion (fun r ↦ Pk.filter fun B ↦ (A ∩ B).card = r) := by
      ext B; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hB, hge⟩ ↦
          ⟨(A ∩ B).card, ⟨hge, hAc ▸ Finset.card_le_card Finset.inter_subset_left⟩, hB, rfl⟩,
        fun ⟨r, ⟨hge, _⟩, hB, hr⟩ ↦ ⟨hB, hr ▸ hge⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 k : Set ℕ)
        (fun r ↦ Pk.filter fun B ↦ (A ∩ B).card = r) := fun r₁ _ r₂ _ hne ↦
      Finset.disjoint_left.mpr fun B h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hhigh : (∑ B ∈ Pk.filter (fun B ↦ ¬ (A ∩ B).card < 2),
        (2 : ℝ) ^ ((A ∩ B).card.choose 2)) ≤ (m.choose k : ℝ) * ((k : ℝ) * q) := by
      rw [hpart, Finset.sum_biUnion hdisj]
      have hfib : ∀ r ∈ Finset.Icc 2 k,
          (∑ B ∈ Pk.filter (fun B ↦ (A ∩ B).card = r), (2 : ℝ) ^ ((A ∩ B).card.choose 2)) ≤
            (m.choose k : ℝ) * q := by
        intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr2, hrk⟩
        have hcard_fib :
            (Pk.filter fun B ↦ (A ∩ B).card = r).card ≤ k.choose r * m.choose (k - r) := by
          have hinj : (Pk.filter fun B ↦ (A ∩ B).card = r).card ≤ ((A.powersetCard r) ×ˢ
              ((Finset.univ : Finset (Fin m)).powersetCard (k - r))).card := by
            refine Finset.card_le_card_of_injOn (fun B ↦ (A ∩ B, B \ A)) (fun B hB ↦ ?_)
              fun B₁ _ B₂ _ heq ↦ by
                rcases Prod.mk.inj heq with ⟨hi, hs⟩
                rw [← Finset.sdiff_union_inter B₁ A, ← Finset.sdiff_union_inter B₂ A,
                  Finset.inter_comm B₁ A, Finset.inter_comm B₂ A, hs, hi]
            rcases Finset.mem_filter.mp hB with ⟨hBPk, hBr⟩
            have hBc := (Finset.mem_powersetCard.mp hBPk).2
            refine Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hBr⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
            have hsdiff := Finset.card_sdiff_add_card_inter B A
            rw [Finset.inter_comm, hBr, hBc] at hsdiff; change (B \ A).card = k - r; omega
          simpa [Finset.card_product, Finset.card_powersetCard, hAc, Fintype.card_fin] using hinj
        rw [Finset.sum_congr rfl (fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]),
          Finset.sum_const, nsmul_eq_mul]
        have hmk_sub_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnat_bd : ((k.choose r * m.choose (k - r) : ℕ) : ℝ) ≤
            (m.choose k : ℝ) * ((k : ℝ) ^ 2 / ((m - k : ℕ) : ℝ)) ^ r := by
          rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hmk_sub_pos r)]
          exact_mod_cast choose_mul_choose_sub_bound hrk hk_le_m
        have h2_bd : ((2 : ℝ) ^ (r.choose 2) : ℝ) ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ ((k : ℝ) / 2)),
            ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [Nat.cast_choose_two]
          have hrk_real : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith
        calc ((Pk.filter fun B ↦ (A ∩ B).card = r).card : ℝ) * (2 : ℝ) ^ (r.choose 2)
            ≤ ((k.choose r * m.choose (k - r) : ℕ) : ℝ) *
                ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ r :=
              mul_le_mul (by exact_mod_cast hcard_fib) h2_bd (by positivity) (by positivity)
          _ ≤ (m.choose k : ℝ) * ((k : ℝ) ^ 2 / ((m - k : ℕ) : ℝ)) ^ r *
                ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ r :=
              mul_le_mul_of_nonneg_right hnat_bd (by positivity)
          _ = (m.choose k : ℝ) * q ^ r := by
              rw [mul_assoc, ← mul_pow]; congr 2; simp [q, div_mul_eq_mul_div]
          _ ≤ (m.choose k : ℝ) * q := by
              simpa [pow_one] using mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hq0 hq1 (by omega : 1 ≤ r)) (by positivity)
      calc ∑ r ∈ Finset.Icc 2 k, ∑ B ∈ Pk.filter (fun B ↦ (A ∩ B).card = r),
            (2 : ℝ) ^ ((A ∩ B).card.choose 2)
          ≤ ∑ _ ∈ Finset.Icc 2 k, (m.choose k : ℝ) * q := Finset.sum_le_sum hfib
        _ ≤ (k : ℝ) * ((m.choose k : ℝ) * q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : k + 1 - 2 ≤ k)
        _ = (m.choose k : ℝ) * ((k : ℝ) * q) := by ring
    calc (∑ B ∈ Pk, (2 : ℝ) ^ ((A ∩ B).card.choose 2))
        = (∑ B ∈ Pk.filter (fun B ↦ (A ∩ B).card < 2),
              (2 : ℝ) ^ ((A ∩ B).card.choose 2)) +
            (∑ B ∈ Pk.filter (fun B ↦ ¬ (A ∩ B).card < 2),
              (2 : ℝ) ^ ((A ∩ B).card.choose 2)) :=
          (Finset.sum_filter_add_sum_filter_not Pk (fun B ↦ (A ∩ B).card < 2)
            (fun B ↦ (2 : ℝ) ^ ((A ∩ B).card.choose 2))).symm
      _ ≤ (m.choose k : ℝ) + (m.choose k : ℝ) * ((k : ℝ) * q) := add_le_add hlow hhigh
      _ = (m.choose k : ℝ) * (1 + (k : ℝ) * q) := by ring
  have hM2_le : M2 ≤ M1 ^ 2 * (1 + (k : ℝ) * q) := by
    rw [hM2, hM1]
    calc (1 / 2 : ℝ) ^ (2 * k.choose 2) * ∑ A ∈ Pk, ∑ B ∈ Pk, (2 : ℝ) ^ ((A ∩ B).card.choose 2)
        ≤ (1 / 2 : ℝ) ^ (2 * k.choose 2) * ∑ _ ∈ Pk, (m.choose k : ℝ) * (1 + (k : ℝ) * q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_bound) (by positivity)
      _ = ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ (k.choose 2)) ^ 2 * (1 + (k : ℝ) * q) := by
          rw [Finset.sum_const, hPk_card, nsmul_eq_mul, mul_pow, ← pow_mul, mul_comm (k.choose 2) 2]
          ring
  have hE_eq : (erdosRenyiHalf m).real
      {G | ∃ A : Finset (Fin m), A.card = k ∧ G.IsClique (A : Set (Fin m))} =
      (Efin.card : ℝ) / (2 : ℝ) ^ (m.choose 2) := by
    rw [erdosRenyiHalf_real_apply]; congr 2; rw [← Set.ncard_coe_finset]; congr 1; ext G
    simp only [Efin, Z, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_pos,
      Finset.card_pos, Finset.Nonempty]
    exact ⟨fun ⟨A, hA, hcl⟩ ↦ ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩, hcl⟩,
      fun ⟨A, hAPk, hcl⟩ ↦ ⟨A, (Finset.mem_powersetCard.mp hAPk).2, hcl⟩⟩
  have hM1_pos : 0 < M1 := by
    rw [hM1]; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk_le_m)) (by positivity)
  have hcs_div : M1 ^ 2 ≤ (erdosRenyiHalf m).real
      {G | ∃ A : Finset (Fin m), A.card = k ∧ G.IsClique (A : Set (Fin m))} * M2 := by
    rw [hE_eq]
    calc M1 ^ 2 = (∑ G, Z G) ^ 2 / (2 : ℝ) ^ (2 * m.choose 2) := by
          simp only [M1, div_pow, ← pow_mul, mul_comm (m.choose 2) 2]
      _ ≤ ((Efin.card : ℝ) * ∑ G, Z G ^ 2) / (2 : ℝ) ^ (2 * m.choose 2) :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = ((Efin.card : ℝ) / (2 : ℝ) ^ (m.choose 2)) * M2 := by
          simp only [M2, div_mul_div_comm, ← pow_add, two_mul]
  rw [div_le_iff₀ (by have : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0; linarith)]
  have hmul := le_trans hcs_div (mul_le_mul_of_nonneg_left hM2_le measureReal_nonneg)
  nlinarith [sq_pos_of_pos hM1_pos]

private noncomputable def oneRoundQueries (n m : ℕ) (hm : m ≤ n) : List (VertexPair n) :=
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hm
  ((Finset.univ : Finset {p : Fin m × Fin m // p.1 < p.2}).image
    fun p ↦ mkVertexPair (emb p.1.1) (emb p.1.2) (emb.injective.ne p.2.ne)).toList

private noncomputable def oneRoundGraph (n m : ℕ) (hm : m ≤ n)
    (ans : Fin (oneRoundQueries n m hm).length → Bool) : SimpleGraph (Fin m) :=
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hm
  let queries := oneRoundQueries n m hm
  { Adj := fun a b ↦ ∃ hab : a ≠ b, ∃ i : Fin queries.length,
      queries.get i = mkVertexPair (emb a) (emb b) (emb.injective.ne hab) ∧ ans i = true
    symm := ⟨fun _ _ ⟨hab, i, hi, hans⟩ ↦ ⟨hab.symm, i, by rwa [mkVertexPair_symm], hans⟩⟩
    loopless := ⟨fun _ ⟨hab, _⟩ ↦ hab rfl⟩ }

private noncomputable def oneRoundMaxCliquePack (n m : ℕ) (hm : m ≤ n)
    (ans : Fin (oneRoundQueries n m hm).length → Bool) :
    {A : Finset (Fin m) //
      (oneRoundGraph n m hm ans).IsClique (A : Set (Fin m)) ∧
      ∀ B : Finset (Fin m),
        (oneRoundGraph n m hm ans).IsClique (B : Set (Fin m)) → B.card ≤ A.card} := by
  classical
  let H := oneRoundGraph n m hm ans
  let cliques := Finset.univ.filter fun A : Finset (Fin m) ↦ H.IsClique (A : Set (Fin m))
  have hex : ∃ A ∈ cliques, ∀ B ∈ cliques, B.card ≤ A.card :=
    Finset.exists_max_image cliques Finset.card ⟨∅, by simp [cliques]⟩
  exact ⟨hex.choose, (Finset.mem_filter.mp hex.choose_spec.1).2,
    fun B hB ↦ hex.choose_spec.2 B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

private noncomputable def oneRoundCliqueAlg (n m : ℕ) (hm : m ≤ n) : RoundQueryAlg n 1 :=
  .step (oneRoundQueries n m hm) fun ans ↦
    .done ((oneRoundMaxCliquePack n m hm ans).1.map (Fin.castLEEmb hm))

private lemma oneRoundCliqueAlg_spec {n m k : ℕ} (hm : m ≤ n) (G : SimpleGraph (Fin n)) :
    (oneRoundCliqueAlg n m hm).totalQueries G ≤ m * m ∧
    (oneRoundCliqueAlg n m hm).Uncovers G ((oneRoundCliqueAlg n m hm).output G) ∧
    G.IsClique (((oneRoundCliqueAlg n m hm).output G : Finset (Fin n)) : Set (Fin n)) ∧
    ((∃ A : Finset (Fin m),
        A.card = k ∧ (G.comap (Fin.castLEEmb hm)).IsClique (A : Set (Fin m))) →
      k ≤ ((oneRoundCliqueAlg n m hm).output G).card) := by
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hm
  let queries := oneRoundQueries n m hm
  have hmem_Q : ∀ (a b : Fin m) (hab : a ≠ b),
      mkVertexPair (emb a) (emb b) (emb.injective.ne hab) ∈ queries := fun a b hab ↦ by
    simp only [queries, oneRoundQueries, emb, Finset.mem_toList]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Finset.mem_image.mpr ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
    · rw [mkVertexPair_symm]
      exact Finset.mem_image.mpr ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, rfl⟩
  let ansG : Fin queries.length → Bool := fun i ↦ queryEdge G (queries.get i)
  have hHG : oneRoundGraph n m hm ansG = G.comap emb := by
    ext a b; simp only [oneRoundGraph, emb, SimpleGraph.comap_adj]; constructor
    · rintro ⟨hab, i, hi, hans⟩
      have hans' : queryEdge G ((oneRoundQueries n m hm).get i) = true := hans
      have hi' : (oneRoundQueries n m hm).get i =
          mkVertexPair ((Fin.castLEEmb hm) a) ((Fin.castLEEmb hm) b)
            ((Fin.castLEEmb hm).injective.ne hab) := hi
      rw [hi', queryEdge_eq_true_iff, coe_mkVertexPair, mem_edgeSet] at hans'
      exact hans'
    · intro hadj; have hab : a ≠ b := fun h ↦ G.ne_of_adj hadj (congrArg emb h)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hmem_Q a b hab)
      exact ⟨hab, i, hi, by
        simp only [ansG, hi, queryEdge_eq_true_iff, coe_mkVertexPair, mem_edgeSet]; exact hadj⟩
  let Amax := (oneRoundMaxCliquePack n m hm ansG).1
  have hAmax_spec := (oneRoundMaxCliquePack n m hm ansG).2
  have hout : (oneRoundCliqueAlg n m hm).output G = Amax.map emb := by
    simp only [oneRoundCliqueAlg, RoundQueryAlg.output_step, RoundQueryAlg.output_done]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [oneRoundCliqueAlg, oneRoundQueries, RoundQueryAlg.totalQueries_step,
      RoundQueryAlg.totalQueries_done, add_zero, Finset.length_toList]
    refine Finset.card_image_le.trans ?_
    calc (Finset.univ : Finset {p : Fin m × Fin m // p.1 < p.2}).card
        ≤ (Finset.univ : Finset (Fin m × Fin m)).card := by
          rw [Finset.card_univ, Finset.card_univ]; exact Fintype.card_subtype_le _
      _ = m * m := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  · rw [hout, RoundQueryAlg.uncovers_iff]; intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨b, _, rfl⟩
    rw [RoundQueryAlg.mem_queriedPairs]; refine ⟨(0 : Fin 1), ?_⟩
    simp only [oneRoundCliqueAlg, RoundQueryAlg.trace_step, RoundQueryAlg.trace_done,
      List.map_nil, List.append_nil, List.mem_map]
    exact ⟨_, hmem_Q a b fun h ↦ huv (congrArg emb h), rfl⟩
  · rw [hout]
    have hcl_Amax : (G.comap emb).IsClique (Amax : Set (Fin m)) := by
      rw [← hHG]; exact hAmax_spec.1
    intro u hu v hv huv
    rcases Finset.mem_coe.mp hu |> Finset.mem_map.mp with ⟨a, ha, rfl⟩
    rcases Finset.mem_coe.mp hv |> Finset.mem_map.mp with ⟨b, hb, rfl⟩
    exact hcl_Amax ha hb fun h ↦ huv (congrArg emb h)
  · rintro ⟨A, hAk, hAcl⟩; rw [hout, Finset.card_map, ← hAk]
    exact hAmax_spec.2 A (by rw [hHG]; exact hAcl)

private lemma achievesClique_of_pos_of_lt_delta_div_four {δ α : ℝ} {ℓ : ℕ∞}
    (hδ : δ ∈ Set.Icc 1 2) (hℓ : 1 ≤ ℓ) (hα₀ : 0 < α) (hα : α < δ / 4) :
    AchievesClique δ ℓ α := by
  rw [achievesClique_iff]
  let m : ℕ → ℕ := fun n ↦ min n ⌊(n : ℝ) ^ (δ / 2)⌋₊
  have hm_le : ∀ n, m n ≤ n := fun n ↦ min_le_left _ _
  refine ⟨fun n ↦ ⟨1, oneRoundCliqueAlg n (m n) (hm_le n)⟩, ?_, ?_⟩
  · refine (eventually_ge_atTop 1).mono fun n hn ↦ ⟨hℓ, fun G ↦ ?_⟩
    have hm_real : (m n : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity))
    calc (((oneRoundCliqueAlg n (m n) (hm_le n)).totalQueries G : ℕ) : ℝ)
        ≤ (m n : ℝ) * (m n : ℝ) := by
          exact_mod_cast (oneRoundCliqueAlg_spec (k := 0) (hm_le n) G).1
      _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
          mul_le_mul hm_real hm_real (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; ring
  · let k : ℕ → ℕ := fun n ↦ ⌈α * Real.logb 2 (n : ℝ)⌉₊
    let C1 : ℝ := α * (16 / (δ * Real.log 2)) + 1
    have hδ_pos : 0 < δ := by linarith [hδ.1]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC1_pos : 0 < C1 := by positivity
    let B : ℕ → ℝ := fun n ↦ 2 * C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-3 * δ / 16)
    have hB_tend : Tendsto B atTop (nhds 0) := by
      simpa [B, neg_div] using (((tendsto_rpow_neg_atTop (by positivity : 0 < 3 * δ / 16)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ)))
    have hlow_tend : Tendsto (fun n ↦ 1 / (1 + B n)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n ↦ 1 + B n) atTop (nhds (1 + 0)) := tendsto_const_nhds.add hB_tend
      rw [add_zero] at h1; simpa [one_div] using h1.inv₀ (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    refine ((eventually_ge_atTop 2).and (((Filter.Tendsto.const_mul_atTop hα₀
      ((Real.tendsto_logb_atTop (b := (2 : ℝ)) (by norm_num)).comp
        tendsto_natCast_atTop_atTop)).eventually_ge_atTop 2).and
      ((((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 4).and
      ((((tendsto_rpow_atTop (by positivity : 0 < 7 * δ / 16)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * C1)).and
      ((hB_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le))))).mono
      fun n ⟨hn2, hkn2, hr1, hr2, hB1⟩ ↦ ?_
    dsimp only [Function.comp_apply] at hkn2 hr1 hr2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn2
    have hm_eq : m n = ⌊(n : ℝ) ^ (δ / 2)⌋₊ := min_eq_right <| Nat.floor_le_of_le <|
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hδ.2])).trans_eq (Real.rpow_one _)
    have hlog_bd : Real.logb 2 (n : ℝ) ≤ (16 / (δ * Real.log 2)) * (n : ℝ) ^ (δ / 16) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 16))
      rw [Real.log_rpow hn_pos] at h1; rw [Real.logb, div_le_iff₀ hlog2_pos]
      have h3 : Real.log (n : ℝ) ≤ 16 / δ * (n : ℝ) ^ (δ / 16) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
      exact h3.trans_eq (by field_simp [hδ_pos.ne', hlog2_pos.ne'])
    have hk_lt : (k n : ℝ) ≤ α * Real.logb 2 (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hα₀.le (Real.logb_nonneg (by norm_num) hn1))).le
    have hk_bd : (k n : ℝ) ≤ C1 * (n : ℝ) ^ (δ / 16) := by
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 16) := Real.one_le_rpow hn1 (by positivity)
      calc (k n : ℝ)
          ≤ α * ((16 / (δ * Real.log 2)) * (n : ℝ) ^ (δ / 16)) + (n : ℝ) ^ (δ / 16) := by
            nlinarith [mul_le_mul_of_nonneg_left hlog_bd hα₀.le]
        _ = C1 * (n : ℝ) ^ (δ / 16) := by simp [C1]; ring
    have hk_quarter : (k n : ℝ) ≤ (1 / 4) * (n : ℝ) ^ (δ / 2) := by
      have hsplit : (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (7 * δ / 16) * (n : ℝ) ^ (δ / 16) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit]; nlinarith [Real.rpow_pos_of_pos hn_pos (δ / 16)]
    have hm_gt : (n : ℝ) ^ (δ / 2) - 1 ≤ (m n : ℝ) := by
      rw [hm_eq]; linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (δ / 2))]
    have hk2 : 2 ≤ k n := by exact_mod_cast le_trans hkn2 (Nat.le_ceil _)
    have h2k_le_m : 2 * k n ≤ m n := by exact_mod_cast (by linarith : 2 * (k n : ℝ) ≤ (m n : ℝ))
    have hmk_ge : (1 / 2) * (n : ℝ) ^ (δ / 2) ≤ ((m n - k n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k n ≤ m n)]; linarith
    have h2pow_bd : (2 : ℝ) ^ ((k n : ℝ) / 2) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 8) := by
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
      calc (2 : ℝ) ^ ((k n : ℝ) / 2) ≤ (2 : ℝ) ^ (1 / 2 + δ / 8 * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 8) := by
            rw [Real.rpow_add (by norm_num), mul_comm (δ / 8), Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    let q : ℝ := (k n : ℝ) ^ 2 * (2 : ℝ) ^ ((k n : ℝ) / 2) / ((m n - k n : ℕ) : ℝ)
    have hkq_le : (k n : ℝ) * q ≤ B n := by
      have hk3 : (k n : ℝ) ^ 3 ≤ C1 ^ 3 * ((n : ℝ) ^ (δ / 16)) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk_bd 3
      have hp3 : ((n : ℝ) ^ (δ / 16)) ^ 3 * (n : ℝ) ^ (δ / 8) = (n : ℝ) ^ (5 * δ / 16) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 16)), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      have hnum : (k n : ℝ) ^ 3 * (2 : ℝ) ^ ((k n : ℝ) / 2) ≤
          C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 * δ / 16) := by
        calc (k n : ℝ) ^ 3 * (2 : ℝ) ^ ((k n : ℝ) / 2)
            ≤ (C1 ^ 3 * ((n : ℝ) ^ (δ / 16)) ^ 3) *
                ((2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (δ / 8)) :=
              mul_le_mul hk3 h2pow_bd (by positivity) (by positivity)
          _ = C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 * δ / 16) := by rw [← hp3]; ring
      rw [show (k n : ℝ) * q =
            (k n : ℝ) ^ 3 * (2 : ℝ) ^ ((k n : ℝ) / 2) / ((m n - k n : ℕ) : ℝ)
          by simp only [q]; ring,
        div_le_iff₀ (by have := Real.rpow_pos_of_pos hn_pos (δ / 2); linarith)]
      have hBn_mul : B n * ((1 / 2) * (n : ℝ) ^ (δ / 2)) =
          C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 * δ / 16) := by
        have hp : (n : ℝ) ^ (-3 * δ / 16) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (5 * δ / 16) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        simp only [B]
        calc 2 * C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-3 * δ / 16) *
              (1 / 2 * (n : ℝ) ^ (δ / 2))
            = C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) *
                ((n : ℝ) ^ (-3 * δ / 16) * (n : ℝ) ^ (δ / 2)) := by ring
          _ = C1 ^ 3 * (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (5 * δ / 16) := by rw [hp]
      exact (hBn_mul ▸ hnum).trans (mul_le_mul_of_nonneg_left hmk_ge (by positivity))
    have hq1 : q ≤ 1 := by
      have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) hk2
      have hq_nn : 0 ≤ q := by positivity
      nlinarith
    have hsm := erdosRenyiHalf_real_exists_clique_ge hk2 h2k_le_m hq1
    have hmap := SimpleGraph.map_comap_binomialRandom (Fin.castLEEmb (hm_le n)).injective halfProb
    have hpull : (erdosRenyiHalf (m n)).real
        {G' | ∃ A : Finset (Fin (m n)), A.card = k n ∧ G'.IsClique (A : Set (Fin (m n)))} ≤
        (erdosRenyiHalf n).real {G | (oneRoundCliqueAlg n (m n) (hm_le n)).Uncovers G
              ((oneRoundCliqueAlg n (m n) (hm_le n)).output G) ∧
            G.IsClique
              (((oneRoundCliqueAlg n (m n) (hm_le n)).output G : Finset (Fin n)) : Set (Fin n)) ∧
            α * Real.logb 2 (n : ℝ) ≤
              (((oneRoundCliqueAlg n (m n) (hm_le n)).output G).card : ℝ)} := by
      have hmap' : Measure.map (SimpleGraph.comap (Fin.castLEEmb (hm_le n))) (erdosRenyiHalf n) =
          erdosRenyiHalf (m n) := hmap
      rw [← hmap', measureReal_def,
        Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet,
        ← measureReal_def]
      refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
      have hspec := oneRoundCliqueAlg_spec (k := k n) (hm_le n) G
      exact ⟨hspec.2.1, hspec.2.2.1,
        le_trans (Nat.le_ceil _) (by exact_mod_cast hspec.2.2.2 hG)⟩
    exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) (le_trans hsm hpull)

/-- Non-vacuity lower bound `δ / 4 ≤ alphaStarClique δ ℓ` for all `δ ∈ [1, 2]` and `1 ≤ ℓ`,
witnessed by an explicit 1-round clique-finding algorithm via the second moment method. -/
theorem delta_div_four_le_alphaStarClique {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) (hℓ : 1 ≤ ℓ) :
    δ / 4 ≤ alphaStarClique δ ℓ := by
  rw [alphaStarClique_def]; by_contra hlt; push Not at hlt
  let α : ℝ := max (δ / 8) ((sSup {α' : ℝ | AchievesClique δ ℓ α'} + δ / 4) / 2)
  have hle := le_csSup (bddAbove_achievesClique δ ℓ)
    (achievesClique_of_pos_of_lt_delta_div_four (α := α) hδ hℓ
      (lt_of_lt_of_le (by linarith [hδ.1]) (le_max_left _ _))
      (max_lt (by linarith [hδ.1]) (by linarith)))
  have hlt' : sSup {α' : ℝ | AchievesClique δ ℓ α'} < α :=
    lt_of_lt_of_le (by linarith :
      sSup {α' : ℝ | AchievesClique δ ℓ α'} < (sSup {α' : ℝ | AchievesClique δ ℓ α'} + δ / 4) / 2)
      (le_max_right _ _)
  linarith [hle, hlt']

/-- Any `α ∈ (0, δ / 4)` is achievable for induced edge density `η ≤ 1` in `1 ≤ ℓ` rounds with
`n ^ δ` queries (`δ ∈ [1, 2]`). -/
theorem achievesDense_of_pos_of_lt_delta_div_four {δ η α : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hℓ : 1 ≤ ℓ) (hη : η ≤ 1) (hα₀ : 0 < α) (hα : α < δ / 4) :
    AchievesDense δ ℓ η α := by
  rcases (achievesDense_iff δ ℓ 1 α).mp ((achievesDense_one_iff_achievesClique hα₀).mpr
    (achievesClique_of_pos_of_lt_delta_div_four hδ hℓ hα₀ hα)) with ⟨alg, hbud, hprob⟩
  rw [achievesDense_iff]
  exact ⟨alg, hbud, tendsto_of_tendsto_of_tendsto_of_le_of_le' hprob tendsto_const_nhds
    (Eventually.of_forall fun n ↦ measureReal_mono
      (fun G ⟨hunc, hcard2, hdens, hsize⟩ ↦ ⟨hunc, hcard2, le_trans hη hdens, hsize⟩)
      (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

/-- Non-vacuity lower bound `δ / 4 ≤ alphaStarDense δ ℓ η` for `δ ∈ [1, 2]`, `1 ≤ ℓ`, and
`η ∈ (1 / 2, 1]`. -/
theorem delta_div_four_le_alphaStarDense {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hℓ : 1 ≤ ℓ) (hη : η ∈ Set.Ioc (1 / 2) 1) :
    δ / 4 ≤ alphaStarDense δ ℓ η := by
  rw [alphaStarDense_def]; by_contra hlt; push Not at hlt
  let α : ℝ := max (δ / 8) ((sSup {α' : ℝ | AchievesDense δ ℓ η α'} + δ / 4) / 2)
  have hle := le_csSup (bddAbove_achievesDense δ ℓ hη.1 hη.2)
    (achievesDense_of_pos_of_lt_delta_div_four (α := α) hδ hℓ hη.2
      (lt_of_lt_of_le (by linarith [hδ.1]) (le_max_left _ _))
      (max_lt (by linarith [hδ.1]) (by linarith)))
  have hlt' : sSup {α' : ℝ | AchievesDense δ ℓ η α'} < α :=
    lt_of_lt_of_le (by linarith :
      sSup {α' : ℝ | AchievesDense δ ℓ η α'} <
        (sSup {α' : ℝ | AchievesDense δ ℓ η α'} + δ / 4) / 2)
      (le_max_right _ _)
  linarith [hle, hlt']

/-! ### Parallel Disjoint-Block Query Amplification (Final Remark) and Yao Averaging -/

private def blockEmb {b m n : ℕ} (hb : b * m ≤ n) (j : Fin b) : Fin m ↪ Fin n where
  toFun x := ⟨j.val * m + x.val, by
    calc j.val * m + x.val < j.val * m + m := Nat.add_lt_add_left x.isLt _
      _ = (j.val + 1) * m := by ring
      _ ≤ b * m := Nat.mul_le_mul_right m j.isLt
      _ ≤ n := hb⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h))

private lemma blockEmb_ne_of_ne {b m n : ℕ} (hb : b * m ≤ n) {j₁ j₂ : Fin b} (hj : j₁ ≠ j₂)
    (x₁ x₂ : Fin m) : blockEmb hb j₁ x₁ ≠ blockEmb hb j₂ x₂ := by
  intro heq
  have hval : j₁.val * m + x₁.val = j₂.val * m + x₂.val := Fin.ext_iff.mp heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hle : (j₁.val + 1) * m ≤ j₂.val * m := Nat.mul_le_mul_right m hlt
    have : j₁.val * m + x₁.val < (j₁.val + 1) * m := by
      have := x₁.isLt; nlinarith
    omega
  · have hle : (j₂.val + 1) * m ≤ j₁.val * m := Nat.mul_le_mul_right m hgt
    have : j₂.val * m + x₂.val < (j₂.val + 1) * m := by
      have := x₂.isLt; nlinarith
    omega

private lemma erdosRenyiHalf_real_forall_block_mem {b m n : ℕ} (hb : b * m ≤ n)
    (E : Set (SimpleGraph (Fin m))) :
    (erdosRenyiHalf n).real {G : SimpleGraph (Fin n) |
      ∀ j : Fin b, G.comap (blockEmb hb j) ∈ E} = ((erdosRenyiHalf m).real E) ^ b := by
  classical
  let u : Set (Sym2 (Fin n)) := Sym2.diagSetᶜ
  let recon : Fin b → Set (Sym2 (Fin n)) → SimpleGraph (Fin m) :=
    fun j S ↦ SimpleGraph.fromEdgeSet (Sym2.map (blockEmb hb j) ⁻¹' S)
  have hcomap_from : ∀ (j : Fin b) (S : Set (Sym2 (Fin n))),
      (SimpleGraph.fromEdgeSet S).comap (blockEmb hb j) = recon j S := fun j S ↦ by
    ext x y; simp [recon, fromEdgeSet_adj, (blockEmb hb j).injective.ne_iff]
  have hm_recon : ∀ j : Fin b, Measurable (recon j) :=
    fun j ↦ measurable_fromEdgeSet.comp (ProbabilityTheory.measurable_preimage_set _)
  let Vblk : Fin b → Set (Sym2 (Fin n)) := fun j ↦ Set.range (Sym2.map (blockEmb hb j))
  have hdisj_blk : ∀ {j₁ j₂ : Fin b}, j₁ ≠ j₂ → Disjoint (Vblk j₁) (Vblk j₂) := by
    intro j₁ j₂ hj; rw [Set.disjoint_left]; rintro _ ⟨z₁, rfl⟩ ⟨z₂, h2⟩
    induction z₁ using Sym2.ind with | _ x₁ y₁ =>
    induction z₂ using Sym2.ind with | _ x₂ y₂ =>
    change s(blockEmb hb j₂ x₂, blockEmb hb j₂ y₂) =
      s(blockEmb hb j₁ x₁, blockEmb hb j₁ y₁) at h2
    rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact blockEmb_ne_of_ne hb hj.symm x₂ x₁ h
    · exact blockEmb_ne_of_ne hb hj.symm x₂ y₁ h
  have hrecon_inter : ∀ (j : Fin b) (W : Set (Sym2 (Fin n))), Vblk j ⊆ W →
      ∀ S : Set (Sym2 (Fin n)), recon j (S ∩ W) = recon j S := fun j W hW S ↦ by
    dsimp only [recon]; congr 1; ext z
    change Sym2.map (blockEmb hb j) z ∈ S ∩ W ↔ Sym2.map (blockEmb hb j) z ∈ S
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hW ⟨z, rfl⟩⟩⟩
  let g : Fin b → Set (Sym2 (Fin n)) → Bool := fun j S ↦ if recon j S ∈ E then true else false
  have hg_iff : ∀ (j : Fin b) (S : Set (Sym2 (Fin n))), g j S = true ↔ recon j S ∈ E :=
    fun j S ↦ by simp [g]
  have hm_g : ∀ j : Fin b, Measurable (g j) :=
    fun j ↦ Measurable.ite ((hm_recon j) (Set.toFinite E).measurableSet)
      measurable_const measurable_const
  have hg_inter : ∀ (j : Fin b) (W : Set (Sym2 (Fin n))), Vblk j ⊆ W →
      ∀ S : Set (Sym2 (Fin n)), g j (S ∩ W) = g j S := fun j W hW S ↦ by
    simp [g, hrecon_inter j W hW S]
  have hsingle : ∀ j : Fin b,
      (setBer(u, halfProb)).real {S | recon j S ∈ E} = (erdosRenyiHalf m).real E := fun j ↦ by
    have hmap := SimpleGraph.map_comap_binomialRandom (blockEmb hb j).injective halfProb
    have heq : (G(Fin n, halfProb)).real {G | G.comap (blockEmb hb j) ∈ E} =
        (G(Fin m, halfProb)).real E := by
      rw [← hmap, measureReal_def, measureReal_def,
        Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet]; rfl
    change (setBer(u, halfProb)).real {S | recon j S ∈ E} = (G(Fin m, halfProb)).real E
    rw [← heq, SimpleGraph.binomialRandom_eq_map, measureReal_def, measureReal_def,
      Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet]
    congr 1; congr 1; ext S; simp [hcomap_from]
  have hind_step : ∀ k ≤ b,
      (setBer(u, halfProb)).real {S | ∀ j : Fin b, j.val < k → recon j S ∈ E} =
        ((erdosRenyiHalf m).real E) ^ k := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk1
        let jk : Fin b := ⟨k, Nat.lt_of_succ_le hk1⟩
        let Wlt : Set (Sym2 (Fin n)) := ⋃ (j : Fin b) (_ : j.val < k), Vblk j
        have hdisjW : Disjoint Wlt (Vblk jk) := Set.disjoint_iUnion₂_left.mpr fun j hj ↦
          hdisj_blk (Fin.ne_of_val_ne (ne_of_lt hj))
        let idx : Fin k → Fin b := fun j ↦ ⟨j.1, lt_trans j.2 (Nat.lt_of_succ_le hk1)⟩
        let Flt : Set (Sym2 (Fin n)) → (Fin k → Bool) := fun x j ↦ g (idx j) x
        have hm_Flt : Measurable Flt := measurable_pi_iff.mpr fun j ↦ hm_g (idx j)
        have hind := (ProbabilityTheory.indepFun_inter_setBernoulli u halfProb hdisjW).comp
          hm_Flt (hm_g jk)
        have hFlt_eq : Flt ∘ (fun S : Set (Sym2 (Fin n)) ↦ S ∩ Wlt) = Flt := by
          ext S j : 2
          exact hg_inter (idx j) Wlt
            (fun e he ↦ Set.mem_iUnion₂.mpr ⟨idx j, j.2, he⟩) S
        have hFk_eq : (g jk) ∘ (fun S : Set (Sym2 (Fin n)) ↦ S ∩ Vblk jk) = g jk := by
          ext S : 1; exact hg_inter jk (Vblk jk) Set.Subset.rfl S
        rw [hFlt_eq, hFk_eq] at hind
        let Tlt : Set (Fin k → Bool) := {fun _ ↦ true}
        have hm_prod := ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind
          Tlt {true} (Set.finite_singleton _).measurableSet (Set.finite_singleton _).measurableSet
        have hFlt_pre : Flt ⁻¹' Tlt = {S | ∀ j : Fin b, j.val < k → recon j S ∈ E} := by
          ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Tlt, Flt,
            Set.mem_ofPred_eq, funext_iff, hg_iff]
          exact ⟨fun h j hj ↦ h ⟨j.1, hj⟩, fun h j ↦ h (idx j) j.2⟩
        have hgk_pre : (g jk) ⁻¹' {true} = {S | recon jk S ∈ E} := by
          ext S; simp [hg_iff]
        have hsingle_g :
            (setBer(u, halfProb)).real ((g jk) ⁻¹' {true}) = (erdosRenyiHalf m).real E := by
          rw [hgk_pre]; exact hsingle jk
        have hset_eq : {S : Set (Sym2 (Fin n)) | ∀ j : Fin b, j.val < k + 1 → recon j S ∈ E} =
            (Flt ⁻¹' Tlt) ∩ ((g jk) ⁻¹' {true}) := by
          rw [hFlt_pre, hgk_pre]; ext S
          change (∀ j : Fin b, j.val < k + 1 → recon j S ∈ E) ↔
            (∀ j : Fin b, j.val < k → recon j S ∈ E) ∧ recon jk S ∈ E
          refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h jk (Nat.lt_succ_self k)⟩,
            fun ⟨h1, h2⟩ j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h1 j hlt
          · exact h2
        rw [hset_eq, measureReal_def, hm_prod, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def, hFlt_pre, hsingle_g, ih (by omega), pow_succ]
  change (G(Fin n, halfProb)).real {G | ∀ j : Fin b, G.comap (blockEmb hb j) ∈ E} = _
  rw [SimpleGraph.binomialRandom_eq_map, measureReal_def, Measure.map_apply measurable_fromEdgeSet
    (Set.toFinite _).measurableSet, ← measureReal_def, ← hind_step b le_rfl]
  congr 1; ext S; change (∀ j : Fin b, (SimpleGraph.fromEdgeSet S).comap (blockEmb hb j) ∈ E) ↔
    (∀ j : Fin b, j.val < b → recon j S ∈ E)
  simp only [hcomap_from]; exact ⟨fun h j _ ↦ h j, fun h j ↦ h j j.isLt⟩

private def mapVertexPair {m n : ℕ} (f : Fin m ↪ Fin n) (e : VertexPair m) : VertexPair n :=
  ⟨Sym2.map f e.1, by rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
    simpa [f.injective.eq_iff] using he⟩

private lemma queryEdge_mapVertexPair {m n : ℕ} (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n))
    (e : VertexPair m) : queryEdge G (mapVertexPair f e) = queryEdge (G.comap f) e := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
  exact Bool.eq_iff_iff.mpr (by simp [mapVertexPair])

private noncomputable def lookupAns {n : ℕ} (queries : List (VertexPair n))
    (ans : Fin queries.length → Bool) (e : VertexPair n) : Bool :=
  decide (∃ idx : Fin queries.length, queries.get idx = e ∧ ans idx = true)

private lemma lookupAns_queryEdge_of_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (queries : List (VertexPair n)) {e : VertexPair n} (he : e ∈ queries) :
    lookupAns queries (fun idx ↦ queryEdge G (queries.get idx)) e = queryEdge G e := by
  obtain ⟨idx₀, hidx₀⟩ := List.mem_iff_get.mp he
  refine Bool.eq_iff_iff.mpr ?_; simp only [lookupAns, decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2, fun h ↦ ⟨idx₀, hidx₀, hidx₀.symm ▸ h⟩⟩

private lemma lookupAns_queryEdge_imp {n : ℕ} (G : SimpleGraph (Fin n))
    (queries : List (VertexPair n)) (e : VertexPair n) :
    lookupAns queries (fun idx ↦ queryEdge G (queries.get idx)) e = true →
      queryEdge G e = true := by
  simp only [lookupAns, decide_eq_true_eq]; rintro ⟨_, h1, h2⟩; exact h1 ▸ h2

private def knownGraph {n : ℕ} (known : VertexPair n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, known (mkVertexPair u v h) = true
  symm := ⟨fun _ _ ⟨h, hk⟩ ↦ ⟨h.symm, by rwa [mkVertexPair_symm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private noncomputable def doneOut {m : ℕ} : RoundQueryAlg m 0 → Finset (Fin m)
  | .done out => out

private noncomputable def stepQueries {m r : ℕ} : RoundQueryAlg m (r + 1) → List (VertexPair m)
  | .step q _ => q

private noncomputable def stepFeed {m r : ℕ} (oracle : VertexPair m → Bool) :
    RoundQueryAlg m (r + 1) → RoundQueryAlg m r
  | .step q next => next fun i ↦ oracle (q.get i)

private lemma stepFeed_step {m r : ℕ} (oracle : VertexPair m → Bool) (q : List (VertexPair m))
    (next : (Fin q.length → Bool) → RoundQueryAlg m r) :
    stepFeed oracle (.step q next) = next fun i ↦ oracle (q.get i) := rfl

private noncomputable def parallelRunAux {b m n : ℕ} (hb : b * m ≤ n)
    (prop : ∀ {N : ℕ}, SimpleGraph (Fin N) → Finset (Fin N) → Prop) (k : ℕ) :
    {r : ℕ} → (Fin b → RoundQueryAlg m r) → Finset (VertexPair n) →
      (VertexPair n → Bool) → RoundQueryAlg n r
  | 0, algs, queried, known => by
      classical
      let cand : Fin b → Finset (Fin n) := fun j ↦ (doneOut (algs j)).map (blockEmb hb j)
      let valid : Fin b → Prop := fun j ↦
        (∀ u ∈ cand j, ∀ v ∈ cand j, (h : u ≠ v) → mkVertexPair u v h ∈ queried) ∧
        prop (knownGraph known) (cand j) ∧ k ≤ (cand j).card
      exact if h : ∃ j : Fin b, valid j then .done (cand (Classical.choose h)) else .done ∅
  | _ + 1, algs, queried, known => by
      classical
      let queries := (List.finRange b).flatMap fun j ↦
        (stepQueries (algs j)).map (mapVertexPair (blockEmb hb j))
      exact .step queries fun ans ↦ parallelRunAux hb prop k
        (fun j ↦ stepFeed (fun e ↦ lookupAns queries ans (mapVertexPair (blockEmb hb j) e))
          (algs j))
        (queried ∪ queries.toFinset) (fun e ↦ known e || lookupAns queries ans e)

private lemma parallelRunAux_spec {b m n : ℕ} (hb : b * m ≤ n)
    (prop : ∀ {N : ℕ}, SimpleGraph (Fin N) → Finset (Fin N) → Prop)
    (hpull : ∀ (j : Fin b) (G : SimpleGraph (Fin n)) (S : Finset (Fin m)),
      prop (G.comap (blockEmb hb j)) S ↔ prop G (S.map (blockEmb hb j)))
    (hlocal : ∀ (G₁ G₂ : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G₁.Adj u v ↔ G₂.Adj u v)) → (prop G₁ S ↔ prop G₂ S))
    (k : ℕ) :
    ∀ {r : ℕ} (algs : Fin b → RoundQueryAlg m r) (queried : Finset (VertexPair n))
      (known : VertexPair n → Bool) (G : SimpleGraph (Fin n)),
      (∀ e : VertexPair n,
        (e ∈ queried → known e = queryEdge G e) ∧ (known e = true → queryEdge G e = true)) →
      let P := parallelRunAux hb prop k algs queried known
      P.totalQueries G = ∑ j : Fin b, (algs j).totalQueries (G.comap (blockEmb hb j)) ∧
      ((∃ j : Fin b,
          (let Gj := G.comap (blockEmb hb j); let outj := (algs j).output Gj
            (∀ a ∈ outj, ∀ b' ∈ outj, (hab : a ≠ b') →
              mapVertexPair (blockEmb hb j) (mkVertexPair a b' hab) ∈ queried ∨
              mkVertexPair a b' hab ∈ (algs j).queriedPairs Gj) ∧
            prop Gj outj ∧ k ≤ outj.card)) →
        (∀ u ∈ P.output G, ∀ v ∈ P.output G, (h : u ≠ v) →
          mkVertexPair u v h ∈ queried ∪ P.queriedPairs G) ∧
        prop G (P.output G) ∧ k ≤ (P.output G).card)
  | 0, algs, queried, known, G, hknown => by
      classical dsimp only
      have htot_zero : ∑ j : Fin b, (algs j).totalQueries (G.comap (blockEmb hb j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by cases algs j; exact RoundQueryAlg.totalQueries_done _ _
      have hdone_eq :
          ∀ j : Fin b, doneOut (algs j) = (algs j).output (G.comap (blockEmb hb j)) :=
        fun j ↦ by cases algs j; exact (RoundQueryAlg.output_done _ _).symm
      refine ⟨by simp only [parallelRunAux]; split_ifs <;> simp [htot_zero], ?_⟩
      rintro ⟨j₀, hunc₀, hprop₀, hk₀⟩
      let cand : Fin b → Finset (Fin n) := fun j ↦ (doneOut (algs j)).map (blockEmb hb j)
      let valid : Fin b → Prop := fun j ↦
        (∀ u ∈ cand j, ∀ v ∈ cand j, (h : u ≠ v) → mkVertexPair u v h ∈ queried) ∧
        prop (knownGraph known) (cand j) ∧ k ≤ (cand j).card
      have hadj_known : ∀ (S : Finset (Fin n)),
          (∀ u ∈ S, ∀ v ∈ S, (h : u ≠ v) → mkVertexPair u v h ∈ queried) →
          ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((knownGraph known).Adj u v ↔ G.Adj u v) :=
        fun S hSq u hu v hv huv ↦ by
          simp only [knownGraph]; rw [exists_prop_of_true huv,
            (hknown (mkVertexPair u v huv)).1 (hSq u hu v hv huv), queryEdge_eq_true_iff,
            coe_mkVertexPair, mem_edgeSet]
      have hvalid₀ : valid j₀ := by
        have hcand₀ :
            cand j₀ = ((algs j₀).output (G.comap (blockEmb hb j₀))).map (blockEmb hb j₀) :=
          congrArg (Finset.map (blockEmb hb j₀)) (hdone_eq j₀)
        have hq₀ : ∀ u ∈ cand j₀, ∀ v ∈ cand j₀, (h : u ≠ v) → mkVertexPair u v h ∈ queried := by
          rw [hcand₀]; intro u hu v hv huv
          rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp hv with ⟨b', hb', rfl⟩
          rcases hunc₀ a ha b' hb' (fun h ↦ huv (congrArg _ h)) with hmem | hmem
          · have heq : mapVertexPair (blockEmb hb j₀)
                (mkVertexPair a b' (fun h ↦ huv (congrArg _ h))) =
                mkVertexPair (blockEmb hb j₀ a) (blockEmb hb j₀ b') huv := by
              apply Subtype.ext; simp only [mapVertexPair, coe_mkVertexPair]; rfl
            exact heq ▸ hmem
          · cases h_alg : algs j₀ with | done out => simp [h_alg] at hmem
        have hprop_cand : prop (knownGraph known) (cand j₀) := by
          rw [hlocal (knownGraph known) G (cand j₀) (hadj_known (cand j₀) hq₀), hcand₀]
          exact (hpull j₀ G _).mp hprop₀
        have hk_cand : k ≤ (cand j₀).card := by
          rw [hcand₀, Finset.card_map]; exact hk₀
        exact ⟨hq₀, hprop_cand, hk_cand⟩
      have hex : ∃ j : Fin b, valid j := ⟨j₀, hvalid₀⟩
      have hP_eq :
          parallelRunAux hb prop k algs queried known = .done (cand (Classical.choose hex)) := by
        dsimp only [parallelRunAux]; split_ifs with hif <;> [rfl; exact False.elim (hif hex)]
      have hspec := Classical.choose_spec hex
      rw [hP_eq, RoundQueryAlg.output_done,
        show (RoundQueryAlg.done (cand (Classical.choose hex))).queriedPairs G = ∅
          by ext e; simp,
        Finset.union_empty]
      exact ⟨hspec.1, (hlocal (knownGraph known) G _ (hadj_known _ hspec.1)).mp hspec.2.1,
        hspec.2.2⟩
  | r + 1, algs, queried, known, G, hknown => by
      classical dsimp only
      let queries := (List.finRange b).flatMap fun j ↦
        (stepQueries (algs j)).map (mapVertexPair (blockEmb hb j))
      let ansG : Fin queries.length → Bool := fun idx ↦ queryEdge G (queries.get idx)
      let algs' : Fin b → RoundQueryAlg m r := fun j ↦
        stepFeed (fun e ↦ lookupAns queries ansG (mapVertexPair (blockEmb hb j) e)) (algs j)
      let queried' := queried ∪ queries.toFinset
      let known' : VertexPair n → Bool := fun e ↦ known e || lookupAns queries ansG e
      have hmem_sub : ∀ (j : Fin b) {e : VertexPair m},
          e ∈ stepQueries (algs j) → mapVertexPair (blockEmb hb j) e ∈ queries :=
        fun j _ he ↦ List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map_of_mem he⟩
      have halgs'_step : ∀ (j : Fin b) (q : List (VertexPair m))
          (next : (Fin q.length → Bool) → RoundQueryAlg m r), algs j = .step q next →
          algs' j = next fun i ↦ queryEdge (G.comap (blockEmb hb j)) (q.get i) :=
        fun j q next h ↦ by
        change stepFeed _ (algs j) = _; rw [h, stepFeed_step]; congr 1; funext i
        rw [lookupAns_queryEdge_of_mem G queries (hmem_sub j (by rw [h]; exact q.get_mem i)),
          queryEdge_mapVertexPair]
      have hknown' : ∀ e : VertexPair n,
          (e ∈ queried' → known' e = queryEdge G e) ∧
          (known' e = true → queryEdge G e = true) := by
        intro e
        have himp : known' e = true → queryEdge G e = true := by
          simp only [known', Bool.or_eq_true]; rintro (h1 | h2)
          · exact (hknown e).2 h1
          · exact lookupAns_queryEdge_imp G queries e h2
        refine ⟨fun he ↦ ?_, himp⟩
        rcases Finset.mem_union.mp he with h1 | h2
        · have hk := (hknown e).1 h1; cases hq : queryEdge G e
          · exact Bool.eq_false_iff.mpr fun ht ↦ by rw [himp ht] at hq; cases hq
          · simp [known', hk, hq]
        · have hl := lookupAns_queryEdge_of_mem G queries (List.mem_toFinset.mp h2)
          cases hq : queryEdge G e
          · exact Bool.eq_false_iff.mpr fun ht ↦ by rw [himp ht] at hq; cases hq
          · rw [hq] at hl; exact Bool.or_eq_true_iff.mpr (Or.inr hl)
      have ih := parallelRunAux_spec hb prop hpull hlocal k algs' queried' known' G hknown'
      have hP_step : parallelRunAux hb prop k algs queried known =
          .step queries fun ans ↦ parallelRunAux hb prop k
            (fun j ↦ stepFeed (fun e ↦ lookupAns queries ans (mapVertexPair (blockEmb hb j) e))
              (algs j))
            (queried ∪ queries.toFinset) (fun e ↦ known e || lookupAns queries ans e) := rfl
      have hlen : queries.length = ∑ j : Fin b, (stepQueries (algs j)).length := by
        simp only [queries, List.length_flatMap, List.length_map, Fin.sum_univ_def]
      have htot : (parallelRunAux hb prop k algs queried known).totalQueries G =
          ∑ j : Fin b, (algs j).totalQueries (G.comap (blockEmb hb j)) := by
        rw [hP_step, RoundQueryAlg.totalQueries_step]
        have hsub_sum :
            (parallelRunAux hb prop k
              (fun j ↦ stepFeed
                (fun e ↦ lookupAns queries (fun i ↦ queryEdge G (queries.get i))
                  (mapVertexPair (blockEmb hb j) e))
                (algs j))
              (queried ∪ queries.toFinset)
              (fun e ↦ known e ||
                lookupAns queries (fun i ↦ queryEdge G (queries.get i)) e)).totalQueries G =
              ∑ j : Fin b, (algs' j).totalQueries (G.comap (blockEmb hb j)) := ih.1
        rw [hsub_sum, hlen, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          cases h : algs j with
          | step q next => rw [halgs'_step j q next h, RoundQueryAlg.totalQueries_step]; rfl
      have hqp_union : queried' ∪ (parallelRunAux hb prop k algs' queried' known').queriedPairs G =
          queried ∪ (parallelRunAux hb prop k algs queried known).queriedPairs G := by
        ext e; simp only [queried', hP_step, Finset.mem_union, List.mem_toFinset,
          RoundQueryAlg.mem_queriedPairs, RoundQueryAlg.trace_step, List.mem_append, List.mem_map]
        constructor
        · rintro ((he | he) | ⟨t, ht⟩)
          · exact Or.inl he
          · exact Or.inr ⟨0, Or.inl ⟨e, he, rfl⟩⟩
          · exact Or.inr ⟨t.succ, Or.inr ⟨(e, t), ht, rfl⟩⟩
        · rintro (he | ⟨t, (⟨e', he', heq⟩ | ⟨⟨e', t'⟩, ht', heq⟩)⟩)
          · exact Or.inl (Or.inl he)
          · exact Or.inl (Or.inr ((Prod.mk.inj heq).1 ▸ he'))
          · exact Or.inr ⟨t', (Prod.mk.inj heq).1 ▸ ht'⟩
      refine ⟨htot, fun ⟨j₀, hunc₀, hprop₀, hk₀⟩ ↦ ?_⟩
      have hout_j₀ : (algs' j₀).output (G.comap (blockEmb hb j₀)) =
          (algs j₀).output (G.comap (blockEmb hb j₀)) := by
        cases h : algs j₀ with
        | step q next => rw [halgs'_step j₀ q next h, RoundQueryAlg.output_step]
      have hchild : ∃ j : Fin b,
          (let Gj := G.comap (blockEmb hb j); let outj := (algs' j).output Gj
            (∀ a ∈ outj, ∀ b' ∈ outj, (hab : a ≠ b') →
              mapVertexPair (blockEmb hb j) (mkVertexPair a b' hab) ∈ queried' ∨
              mkVertexPair a b' hab ∈ (algs' j).queriedPairs Gj) ∧
            prop Gj outj ∧ k ≤ outj.card) := by
        refine ⟨j₀, ?_, hout_j₀.symm ▸ hprop₀, hout_j₀.symm ▸ hk₀⟩
        rw [hout_j₀]; intro a ha b' hb' hab
        rcases hunc₀ a ha b' hb' hab with hq | hqp
        · exact Or.inl (Finset.mem_union_left _ hq)
        · cases h : algs j₀ with
          | step q next =>
              rw [h, RoundQueryAlg.mem_queriedPairs] at hqp
              rcases hqp with ⟨t, ht⟩
              simp only [RoundQueryAlg.trace_step, List.mem_append, List.mem_map] at ht
              rcases ht with ⟨e', he', heq⟩ | ⟨⟨e', t'⟩, ht', heq⟩
              · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr (hmem_sub j₀
                  (by simpa [h, stepQueries] using (Prod.mk.inj heq).1 ▸ he'))))
              · exact Or.inr ((RoundQueryAlg.mem_queriedPairs _ _ _).mpr ⟨t',
                  by rw [halgs'_step j₀ q next h]; exact (Prod.mk.inj heq).1 ▸ ht'⟩)
      have hres := ih.2 hchild
      rw [show (parallelRunAux hb prop k algs queried known).output G =
          (parallelRunAux hb prop k algs' queried' known').output G by
            rw [hP_step, RoundQueryAlg.output_step],
        ← hqp_union]
      exact hres

private lemma achievesWhp_of_achievesProbHalf {δ α α' : ℝ} {ℓ : ℕ∞}
    (prop : ∀ {N : ℕ}, SimpleGraph (Fin N) → Finset (Fin N) → Prop)
    (hpull : ∀ {b m n : ℕ} (hb : b * m ≤ n) (j : Fin b) (G : SimpleGraph (Fin n))
      (S : Finset (Fin m)), prop (G.comap (blockEmb hb j)) S ↔ prop G (S.map (blockEmb hb j)))
    (hlocal : ∀ {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G₁.Adj u v ↔ G₂.Adj u v)) → (prop G₁ S ↔ prop G₂ S))
    (hδ : δ ∈ Set.Icc 1 2) (hα'₀ : 0 < α') (hα' : α' < α)
    (halg : ∃ alg : (m : ℕ) → Σ r : ℕ, RoundQueryAlg m r,
      (∀ᶠ m in atTop, (((alg m).1 : ℕ∞) ≤ ℓ) ∧
        ∀ G : SimpleGraph (Fin m), (((alg m).2.totalQueries G : ℕ) : ℝ) ≤ (m : ℝ) ^ δ) ∧
      ∀ᶠ m in atTop, 1 / 2 ≤ (erdosRenyiHalf m).real
        {G : SimpleGraph (Fin m) | (alg m).2.Uncovers G ((alg m).2.output G) ∧
          prop G ((alg m).2.output G) ∧
          α * Real.logb 2 (m : ℝ) ≤ (((alg m).2.output G).card : ℝ)}) :
    ∃ alg' : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
      (∀ᶠ n in atTop, (((alg' n).1 : ℕ∞) ≤ ℓ) ∧
        ∀ G : SimpleGraph (Fin n), (((alg' n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
      Tendsto (fun n ↦ (erdosRenyiHalf n).real
        {G : SimpleGraph (Fin n) | (alg' n).2.Uncovers G ((alg' n).2.output G) ∧
          prop G ((alg' n).2.output G) ∧
          α' * Real.logb 2 (n : ℝ) ≤ (((alg' n).2.output G).card : ℝ)})
        atTop (nhds 1) := by
  rcases halg with ⟨alg, hbud, hprob⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hbud.and hprob)
  let b : ℕ → ℕ := fun n ↦ ⌊Real.logb 2 (n : ℝ)⌋₊
  let m : ℕ → ℕ := fun n ↦ n / b n
  have hb_mul : ∀ n, b n * m n ≤ n := fun n ↦ Nat.mul_div_le n (b n)
  let k : ℕ → ℕ := fun n ↦ ⌈α * Real.logb 2 (m n : ℝ)⌉₊
  let alg' : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r := fun n ↦
    ⟨(alg (m n)).1, parallelRunAux (hb_mul n) prop (k n) (fun _ ↦ (alg (m n)).2) ∅ (fun _ ↦ false)⟩
  have hα_pos : 0 < α := lt_trans hα'₀ hα'
  let ε : ℝ := (1 - α' / α) / 2
  have hε_pos : 0 < ε := by
    change 0 < (1 - α' / α) / 2; have := (div_lt_one hα_pos).mpr hα'; linarith
  have hε_lt1 : ε < 1 := by
    change (1 - α' / α) / 2 < 1; have := div_pos hα'₀ hα_pos; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Cε : ℝ := 2 / (ε * Real.log 2)
  have hb_atTop : Tendsto b atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((Real.tendsto_logb_atTop (b := (2 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hm_growth : ∀ᶠ n : ℕ in atTop, 1 ≤ b n ∧ m₀ ≤ m n ∧ (n : ℝ) ^ (1 - ε) ≤ (m n : ℝ) := by
    refine ((eventually_ge_atTop 2).and ((hb_atTop.eventually_ge_atTop 1).and
      ((((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * Cε)).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 2 (m₀ + 1 : ℝ)))))).mono
      fun n ⟨hn2, hb1, hr1, hr2⟩ ↦ ?_
    dsimp only [Function.comp_apply] at hr1 hr2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_bd : Real.logb 2 (n : ℝ) ≤ Cε * (n : ℝ) ^ (ε / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (ε / 2))
      rw [Real.log_rpow hn_pos] at h1; rw [Real.logb, div_le_iff₀ hlog2_pos]
      have h2 : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]; linarith
      exact h2.trans_eq (by simp only [Cε]; field_simp [hε_pos.ne', hlog2_pos.ne'])
    have hb_le : (b n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ ε := by
      have hb_fl : (b n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast le_trans (by omega) hn2))
      have hp : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc (b n : ℝ) ≤ Cε * (n : ℝ) ^ (ε / 2) := hb_fl.trans hlog_bd
        _ = (1 / 2) * (2 * Cε) * (n : ℝ) ^ (ε / 2) := by ring
        _ ≤ (1 / 2) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
        _ = (1 / 2) * (n : ℝ) ^ ε := by rw [mul_assoc, hp]
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr hb1
    have hdiv_ge : 2 * (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) / (b n : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      calc 2 * (n : ℝ) ^ (1 - ε) * (b n : ℝ)
          ≤ 2 * (n : ℝ) ^ (1 - ε) * ((1 / 2) * (n : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε := by ring
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have hm_gt : (n : ℝ) / (b n : ℝ) - 1 ≤ (m n : ℝ) := by
      have hlt : (n : ℝ) < ((m n + 1 : ℕ) : ℝ) * (b n : ℝ) := by
        exact_mod_cast (by
          have := Nat.lt_div_mul_add hb1 (a := n); dsimp [m]; linarith : n < (m n + 1) * b n)
      linarith [(div_lt_iff₀ hb_pos).mpr (by simpa [Nat.cast_add_one] using hlt)]
    have hm_rpow : (n : ℝ) ^ (1 - ε) ≤ (m n : ℝ) := by linarith [le_max_left 2 (m₀ + 1 : ℝ)]
    exact ⟨hb1, by
      exact_mod_cast (by linarith [le_max_right 2 (m₀ + 1 : ℝ)] : (m₀ : ℝ) ≤ (m n : ℝ)),
      hm_rpow⟩
  refine ⟨alg', ?_, ?_⟩
  · refine ((eventually_ge_atTop 1).and hm_growth).mono fun n ⟨hn1, hb1, hm_ge, _⟩ ↦ ?_
    rcases hm₀ (m n) hm_ge with ⟨⟨hℓ_m, hq_m⟩, _⟩
    refine ⟨hℓ_m, fun G ↦ ?_⟩
    have hspec := parallelRunAux_spec (hb_mul n) prop (hpull (hb_mul n)) hlocal (k n)
      (fun _ ↦ (alg (m n)).2) ∅ (fun _ ↦ false) G (fun _ ↦ ⟨by simp, by simp⟩)
    have htot_eq : ((alg' n).2.totalQueries G : ℝ) =
        ∑ j : Fin (b n),
          (((alg (m n)).2.totalQueries (G.comap (blockEmb (hb_mul n) j)) : ℕ) : ℝ) := by
      exact_mod_cast hspec.1
    have hb_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr hb1
    have hm_le_div : (m n : ℝ) ≤ (n : ℝ) / (b n : ℝ) := by
      rw [le_div_iff₀ hb_pos, mul_comm]; exact_mod_cast hb_mul n
    rw [htot_eq]
    calc ∑ j : Fin (b n),
          (((alg (m n)).2.totalQueries (G.comap (blockEmb (hb_mul n) j)) : ℕ) : ℝ)
        ≤ ∑ _ : Fin (b n), (m n : ℝ) ^ δ := Finset.sum_le_sum fun j _ ↦ hq_m _
      _ = (b n : ℝ) * (m n : ℝ) ^ δ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (b n : ℝ) * ((n : ℝ) / (b n : ℝ)) ^ δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_div (by linarith [hδ.1])) hb_pos.le
      _ = (n : ℝ) ^ δ * (b n : ℝ) ^ (1 - δ) := by
          rw [Real.div_rpow (Nat.cast_nonneg _) hb_pos.le, mul_div_left_comm]
          conv_lhs => rhs; lhs; rw [← Real.rpow_one (b n : ℝ)]
          rw [← Real.rpow_sub hb_pos]
      _ ≤ (n : ℝ) ^ δ * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hb1) (by linarith [hδ.1]))
          (by positivity)
      _ = (n : ℝ) ^ δ := mul_one _
  · have hlow_tend : Tendsto (fun n ↦ 1 - (1 / 2 : ℝ) ^ b n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp hb_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    refine ((eventually_ge_atTop 2).and hm_growth).mono fun n ⟨hn2, _, hm_ge, hm_rpow⟩ ↦ ?_
    rcases hm₀ (m n) hm_ge with ⟨_, hprob_m⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_ge : α' * Real.logb 2 (n : ℝ) ≤ (k n : ℝ) := by
      have hlog_m := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos hn_pos (1 - ε)) hm_rpow
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog_m
      have hlog_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
      have hcoeff : α' ≤ α * (1 - ε) := by
        simp only [ε]; have := mul_div_cancel₀ α' hα_pos.ne'; linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcoeff hlog_nn)
        (le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_m hα_pos.le)
          (Nat.le_ceil _))
    let Goodm : Set (SimpleGraph (Fin (m n))) :=
      {G' | (alg (m n)).2.Uncovers G' ((alg (m n)).2.output G') ∧
        prop G' ((alg (m n)).2.output G') ∧
        α * Real.logb 2 (m n : ℝ) ≤ (((alg (m n)).2.output G').card : ℝ)}
    let Goodn : Set (SimpleGraph (Fin n)) :=
      {G | (alg' n).2.Uncovers G ((alg' n).2.output G) ∧
        prop G ((alg' n).2.output G) ∧
        α' * Real.logb 2 (n : ℝ) ≤ (((alg' n).2.output G).card : ℝ)}
    have hcompl_sub :
        Goodnᶜ ⊆ {G | ∀ j : Fin (b n), G.comap (blockEmb (hb_mul n) j) ∈ Goodmᶜ} := by
      intro G hGfail j; by_contra hj_good
      rw [Set.mem_compl_iff, not_not] at hj_good
      rcases hj_good with ⟨hunc_j, hprop_j, hsize_j⟩
      have hwin := (parallelRunAux_spec (hb_mul n) prop (hpull (hb_mul n)) hlocal (k n)
        (fun _ ↦ (alg (m n)).2) ∅ (fun _ ↦ false) G (fun _ ↦ ⟨by simp, by simp⟩)).2
        ⟨j, fun a ha b' hb' hab ↦
            Or.inr ((RoundQueryAlg.uncovers_iff _ _ _).mp hunc_j a ha b' hb' hab),
          hprop_j, Nat.ceil_le.mpr hsize_j⟩
      rw [Finset.empty_union] at hwin
      exact hGfail ⟨(RoundQueryAlg.uncovers_iff _ _ _).mpr hwin.1, hwin.2.1,
        le_trans hk_ge (by exact_mod_cast hwin.2.2)⟩
    have hfail_m : (erdosRenyiHalf (m n)).real Goodmᶜ ≤ 1 / 2 := by
      rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; linarith
    have hfail_n : (erdosRenyiHalf n).real Goodnᶜ ≤ (1 / 2 : ℝ) ^ b n :=
      (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans <|
        (erdosRenyiHalf_real_forall_block_mem (hb_mul n) Goodmᶜ).le.trans
        (pow_le_pow_left₀ measureReal_nonneg hfail_m (b n))
    have hgood_n : 1 - (erdosRenyiHalf n).real Goodnᶜ = (erdosRenyiHalf n).real Goodn := by
      rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring
    linarith

/-- Equivalence between high-probability and success-probability `≥ 1 / 2` asymptotic clique
thresholds for all `δ ∈ [1, 2]` and `ℓ : ℕ∞`. -/
theorem sSup_achievesCliqueProbHalf_eq_alphaStarClique {δ : ℝ} (hδ : δ ∈ Set.Icc 1 2) (ℓ : ℕ∞) :
    sSup {α : ℝ | AchievesCliqueProbHalf δ ℓ α} = alphaStarClique δ ℓ := by
  rw [alphaStarClique_def]
  have hbdd_half : BddAbove {α : ℝ | AchievesCliqueProbHalf δ ℓ α} :=
    ⟨2, fun _ h ↦ achievesCliqueProbHalf_le_two h⟩
  have hzero_whp : (0 : ℝ) ∈ {α : ℝ | AchievesClique δ ℓ α} := achievesClique_zero δ ℓ
  refine le_antisymm
    (csSup_le ⟨0, achievesCliqueProbHalf_of_achievesClique hzero_whp⟩ fun α hα ↦ ?_)
    (csSup_le_csSup hbdd_half ⟨0, hzero_whp⟩
      fun _ h ↦ achievesCliqueProbHalf_of_achievesClique h)
  rcases le_or_gt α 0 with hle | hpos
  · exact le_trans hle (le_csSup (bddAbove_achievesClique δ ℓ) hzero_whp)
  · by_contra hgt; push Not at hgt
    let α' : ℝ := max (α / 2) ((sSup {β : ℝ | AchievesClique δ ℓ β} + α) / 2)
    have hpull : ∀ {b m n : ℕ} (hb : b * m ≤ n) (j : Fin b) (G : SimpleGraph (Fin n))
        (S : Finset (Fin m)), (G.comap (blockEmb hb j)).IsClique (S : Set (Fin m)) ↔
          G.IsClique ((S.map (blockEmb hb j) : Finset (Fin n)) : Set (Fin n)) :=
      fun hb j G S ↦ ⟨fun hcl u hu v hv huv ↦ by
          rcases Finset.mem_coe.mp hu |> Finset.mem_map.mp with ⟨a, ha, rfl⟩
          rcases Finset.mem_coe.mp hv |> Finset.mem_map.mp with ⟨b', hb', rfl⟩
          exact hcl ha hb' fun h ↦ huv (congrArg _ h),
        fun hcl a ha b' hb' hab ↦ hcl (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb')
          ((blockEmb hb j).injective.ne hab)⟩
    have hlocal : ∀ {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G₁.Adj u v ↔ G₂.Adj u v)) →
          (G₁.IsClique (S : Set (Fin n)) ↔ G₂.IsClique (S : Set (Fin n))) :=
      fun G₁ G₂ S h ↦ ⟨fun hcl u hu v hv huv ↦ (h u hu v hv huv).mp (hcl hu hv huv),
        fun hcl u hu v hv huv ↦ (h u hu v hv huv).mpr (hcl hu hv huv)⟩
    rcases (achievesCliqueProbHalf_iff δ ℓ α).mp hα with ⟨alg, hbud, hprob⟩
    rcases achievesWhp_of_achievesProbHalf (α := α) (α' := α')
      (fun {N} (G : SimpleGraph (Fin N)) S ↦ G.IsClique (S : Set (Fin N))) hpull hlocal hδ
      (lt_of_lt_of_le (by positivity) (le_max_left _ _))
      (max_lt (by linarith) (by linarith)) ⟨alg, hbud, hprob⟩ with ⟨alg', hbud', hprob'⟩
    have hle := le_csSup (bddAbove_achievesClique δ ℓ)
      ((achievesClique_iff δ ℓ α').mpr ⟨alg', hbud', hprob'⟩)
    have hlt' : sSup {β : ℝ | AchievesClique δ ℓ β} < α' :=
      lt_of_lt_of_le (by linarith :
        sSup {β : ℝ | AchievesClique δ ℓ β} < (sSup {β : ℝ | AchievesClique δ ℓ β} + α) / 2)
        (le_max_right _ _)
    linarith [hle, hlt']

/-- Equivalence between high-probability and success-probability `≥ 1 / 2` asymptotic
dense-subgraph thresholds for `δ ∈ [1, 2]`, `1 ≤ ℓ`, and `η ∈ (1 / 2, 1]`. -/
theorem sSup_achievesDenseProbHalf_eq_alphaStarDense {δ η : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2)
    (hℓ : 1 ≤ ℓ) (hη : η ∈ Set.Ioc (1 / 2) 1) :
    sSup {α : ℝ | AchievesDenseProbHalf δ ℓ η α} = alphaStarDense δ ℓ η := by
  classical rw [alphaStarDense_def]
  have hbdd_half : BddAbove {α : ℝ | AchievesDenseProbHalf δ ℓ η α} :=
    ⟨2 / (1 - binEntropyTwo η), fun _ h ↦ achievesDenseProbHalf_le_two_div hη.1 hη.2 h⟩
  have hpos_whp : AchievesDense δ ℓ η (δ / 8) :=
    achievesDense_of_pos_of_lt_delta_div_four hδ hℓ hη.2 (by linarith [hδ.1]) (by linarith [hδ.1])
  refine le_antisymm
    (csSup_le ⟨δ / 8, achievesDenseProbHalf_of_achievesDense hpos_whp⟩ fun α hα ↦ ?_)
    (csSup_le_csSup hbdd_half ⟨δ / 8, hpos_whp⟩
      fun _ h ↦ achievesDenseProbHalf_of_achievesDense h)
  rcases le_or_gt α 0 with hle | hpos
  · exact le_trans hle (le_trans (by linarith [hδ.1] : (0 : ℝ) ≤ δ / 8)
      (le_csSup (bddAbove_achievesDense δ ℓ hη.1 hη.2) hpos_whp))
  · by_contra hgt; push Not at hgt
    let α' : ℝ := max (α / 2) ((sSup {β : ℝ | AchievesDense δ ℓ η β} + α) / 2)
    have hpull : ∀ {b m n : ℕ} (hb : b * m ≤ n) (j : Fin b) (G : SimpleGraph (Fin n))
        (S : Finset (Fin m)),
        (2 ≤ S.card ∧ η ≤ inducedEdgeDensity (G.comap (blockEmb hb j)) S) ↔
          (2 ≤ (S.map (blockEmb hb j)).card ∧ η ≤ inducedEdgeDensity G (S.map (blockEmb hb j))) :=
      fun {b m n} hb j G S ↦ by
      have hedge_eq :
          (G.induce ((S.map (blockEmb hb j) : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard =
            ((G.comap (blockEmb hb j)).induce (S : Set (Fin m))).edgeSet.ncard := by
        refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
        rw [two_mul_induce_edgeSet_ncard, two_mul_induce_edgeSet_ncard]
        let fprod : Fin m × Fin m → Fin n × Fin n :=
          fun p ↦ (blockEmb hb j p.1, blockEmb hb j p.2)
        have hinj : Function.Injective fprod := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Prod.ext ((blockEmb hb j).injective (Prod.mk.inj h).1)
            ((blockEmb hb j).injective (Prod.mk.inj h).2)
        have himg : {p : Fin n × Fin n |
            p.1 ∈ S.map (blockEmb hb j) ∧ p.2 ∈ S.map (blockEmb hb j) ∧ G.Adj p.1 p.2} =
            fprod '' {p : Fin m × Fin m |
              p.1 ∈ S ∧ p.2 ∈ S ∧ (G.comap (blockEmb hb j)).Adj p.1 p.2} := by
          ext ⟨u, v⟩
          simp only [fprod, Set.mem_image, Finset.mem_map, Set.mem_ofPred_eq,
            SimpleGraph.comap_adj]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, ⟨b', hb', rfl⟩, hadj⟩
            exact ⟨(a, b'), ⟨ha, hb', hadj⟩, rfl⟩
          · rintro ⟨⟨a, b'⟩, ⟨ha, hb', hadj⟩, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, ⟨b', hb', rfl⟩, hadj⟩
        rw [himg, Set.ncard_image_of_injective _ hinj]
      simp only [inducedEdgeDensity_apply, Finset.card_map, hedge_eq]
    have hlocal : ∀ {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (S : Finset (Fin n)),
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (G₁.Adj u v ↔ G₂.Adj u v)) →
          ((2 ≤ S.card ∧ η ≤ inducedEdgeDensity G₁ S) ↔
            (2 ≤ S.card ∧ η ≤ inducedEdgeDensity G₂ S)) := fun {n} G₁ G₂ S hadj ↦ by
      have hedge_eq : (G₁.induce (S : Set (Fin n))).edgeSet.ncard =
          (G₂.induce (S : Set (Fin n))).edgeSet.ncard := by
        refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
        rw [two_mul_induce_edgeSet_ncard, two_mul_induce_edgeSet_ncard]; congr 1; ext ⟨u, v⟩
        change (u ∈ S ∧ v ∈ S ∧ G₁.Adj u v) ↔ (u ∈ S ∧ v ∈ S ∧ G₂.Adj u v)
        refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
        by_cases huv : u = v; · subst huv; simp
        · exact hadj u hu v hv huv
      simp only [inducedEdgeDensity_apply]; rw [hedge_eq]
    rcases (achievesDenseProbHalf_iff δ ℓ η α).mp hα with ⟨alg, hbud, hprob⟩
    rcases achievesWhp_of_achievesProbHalf (α := α) (α' := α')
      (fun G S ↦ 2 ≤ S.card ∧ η ≤ inducedEdgeDensity G S)
      hpull hlocal hδ (lt_of_lt_of_le (by positivity) (le_max_left _ _))
      (max_lt (by linarith) (by linarith))
      ⟨alg, hbud, hprob.mono fun _ hm ↦ by simpa only [and_assoc] using hm⟩
      with ⟨alg', hbud', hprob'⟩
    have hle := le_csSup (bddAbove_achievesDense δ ℓ hη.1 hη.2)
      ((achievesDense_iff δ ℓ η α').mpr ⟨alg', hbud', by simpa only [and_assoc] using hprob'⟩)
    have hlt' : sSup {β : ℝ | AchievesDense δ ℓ η β} < α' :=
      lt_of_lt_of_le (by linarith :
        sSup {β : ℝ | AchievesDense δ ℓ η β} < (sSup {β : ℝ | AchievesDense δ ℓ η β} + α) / 2)
        (le_max_right _ _)
    linarith [hle, hlt']

/-- Yao-style averaging: for any randomized `RoundQueryAlg` family indexed by a probability space
`(Ω, P)` independent of `G ~ erdosRenyiHalf n`, there exists a deterministic realization `ω : Ω`
whose success probability on `erdosRenyiHalf n` is at least the joint success probability under
`P.prod (erdosRenyiHalf n)`. -/
theorem exists_det_alg_ge_prod_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (alg : Ω → Σ r : ℕ, RoundQueryAlg n r)
    (good : SimpleGraph (Fin n) → Finset (Fin n) → Prop)
    (hmeas : MeasurableSet {p : Ω × SimpleGraph (Fin n) |
      (alg p.1).2.Uncovers p.2 ((alg p.1).2.output p.2) ∧
      good p.2 ((alg p.1).2.output p.2)}) :
    ∃ ω : Ω,
      (P.prod (erdosRenyiHalf n)).real {p : Ω × SimpleGraph (Fin n) |
        (alg p.1).2.Uncovers p.2 ((alg p.1).2.output p.2) ∧ good p.2 ((alg p.1).2.output p.2)} ≤
      (erdosRenyiHalf n).real {G : SimpleGraph (Fin n) |
        (alg ω).2.Uncovers G ((alg ω).2.output G) ∧ good G ((alg ω).2.output G)} := by
  classical
  let E : Set (Ω × SimpleGraph (Fin n)) :=
    {p | (alg p.1).2.Uncovers p.2 ((alg p.1).2.output p.2) ∧ good p.2 ((alg p.1).2.output p.2)}
  let f : Ω × SimpleGraph (Fin n) → ℝ := E.indicator 1
  have hf_int : Integrable f (P.prod (erdosRenyiHalf n)) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  let g : Ω → ℝ := fun ω ↦ (erdosRenyiHalf n).real (Prod.mk ω ⁻¹' E)
  have hsec : ∀ ω : Ω, ∫ G, f (ω, G) ∂erdosRenyiHalf n = g ω := fun ω ↦ by
    have : (fun G ↦ f (ω, G)) = (Prod.mk ω ⁻¹' E).indicator 1 := by
      ext G; simp [f, Set.indicator]
    rw [this, integral_indicator_one (Set.toFinite _).measurableSet]
  have hg_int : Integrable g P := by simpa only [hsec] using hf_int.integral_prod_left
  have hprod_eq : (P.prod (erdosRenyiHalf n)).real E = ∫ ω, g ω ∂P := by
    rw [← integral_indicator_one hmeas, MeasureTheory.integral_prod f hf_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hsec)
  by_contra hno; push Not at hno
  let c : ℝ := (P.prod (erdosRenyiHalf n)).real E
  let d : Ω → ℝ := fun ω ↦ c - g ω
  have hd_int : Integrable d P := (integrable_const c).sub hg_int
  have hpos : 0 < ∫ ω, d ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg (f := d) (fun ω ↦ sub_nonneg.mpr (hno ω).le) hd_int,
      show Function.support d = Set.univ by
        ext ω; simp only [Function.mem_support, Set.mem_univ, iff_true, d, sub_ne_zero]
        exact (hno ω).ne']
    simp
  have hzero : ∫ ω, d ω ∂P = 0 := by
    rw [integral_sub (integrable_const c) hg_int, integral_const, probReal_univ, one_smul,
      ← hprod_eq]
    ring
  linarith

end Papers.arxiv_2310_06826
