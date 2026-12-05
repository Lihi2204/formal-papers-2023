module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v1), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2307_04108.EquilibriumPotential

import Mathlib.Data.List.Sort
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Best Response Dynamics, Efficient Computation, and Single-Player PRD Convergence

This module formalizes Section 4 and Appendix B of Kolumbus, Levy, and Nisan
(`arXiv:2307.04108v1`) under standard Lean axioms:
- **Subset bang-per-buck maximization**: $c^* = \max_{s \subseteq G}
  c_s$ attained at `assocBestResponseSupport`, with $c_s < c^*$ whenever $s^* \not\subseteq s$.
- **Continuity of best responses**: continuity of
  `bestResponseThreshold` and `assocBestResponse` on nonnegative pre-prices,
  `effectiveBidProfileSet`, and `bidProfileSet`.
- **Efficient water-filling algorithm**: descending bang-per-buck preorder `goodBangPerBuckLe`
  and linear prefix scan `algFindCStarLoop` / `algFindCStar` computing $c^*$ and $b_i^*$.
- **Sequential best-response convergence**: convergence of $T$-live
  `brTrajectory` to market equilibrium bids in `Metric.infDist` and prices to `equilibriumPrice`.
- **Single-player PRD limit**: Claims 1–3 and Proposition 2 proving
  convergence of single-player PRD updates to `assocBestResponse`.

## Source correspondence

- `\label{lemma:cs_maximum}`: `assocBestResponseSupport`, `subsetBangPerBuck`,
  `bestResponseThreshold_eq_subsetBangPerBuck`, `subsetBangPerBuck_le_bestResponseThreshold`,
  `subsetBangPerBuck_lt_of_not_subset`, `bestResponseThreshold_eq_sup'_subsetBangPerBuck`.
- `\label{lemma:br_cont}`: `continuousOn_bestResponseThreshold`, `continuousOn_assocBestResponse`,
  `continuousOn_assocBestResponse_effectiveBidProfileSet`,
  `continuousOn_assocBestResponse_bidProfileSet`.
- `\label{alg:find_cstar}`, `\label{prop:br_computed_efficiently}`: `goodBangPerBuckLe`,
  `goodBangPerBuckLe_total`, `goodBangPerBuckLe_trans`, `algFindCStarLoop`, `algSortedGoods`,
  `algFindCStar`, `algBestResponse`, `algFindCStar_eq_bestResponseThreshold`,
  `algBestResponse_eq_assocBestResponse`,
  `exists_prefix_subsetBangPerBuck_eq_bestResponseThreshold`.
- `\label{thm:brconvergence}`: `brStep`, `brTrajectory`, `tendsto_brTrajectory_succ_sub`,
  `tendsto_infDist_brTrajectory`, `tendsto_marketPrice_brTrajectory`.
- `\label{prop:prd_to_br}`: `bidSupport`, `prdPlayerBid_eq_self_iff_bangPerBuck`,
  `not_assocBestResponseSupport_subset_of_prdPlayerBid_eq`,
  `buyerUtility_lt_assocBestResponse_of_prdPlayerBid_eq`,
  `not_mapClusterPt_of_prdPlayerBid_eq_ne`, `tendsto_singlePlayer_prd_assocBestResponse`,
  `tendsto_singlePlayer_prd_assocBestResponse_of_pos_val`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset
open scoped Topology

/-! ### 1. Subset Bang-per-Buck Maximization -/

section SubsetBangPerBuck

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Strict bid support $s^* = \{j \in G \mid 0 < b^*_{ij}\}$ of `assocBestResponse M i b`. -/
noncomputable def assocBestResponseSupport (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : Finset G := by
  classical exact Finset.univ.filter fun j ↦ 0 < assocBestResponse M i b j

theorem assocBestResponseSupport_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) [DecidablePred fun j ↦ 0 < assocBestResponse M i b j] :
    assocBestResponseSupport M i b =
      Finset.univ.filter fun j ↦ 0 < assocBestResponse M i b j := by
  ext j; simp [assocBestResponseSupport]

@[simp, grind =]
theorem mem_assocBestResponseSupport_iff {M : LinearFisherMarket B G} [DecidableEq B] {i : B}
    {b : B → G → ℝ} {j : G} :
    j ∈ assocBestResponseSupport M i b ↔ 0 < assocBestResponse M i b j := by
  classical simp [assocBestResponseSupport]

theorem assocBestResponseSupport_congr_prePrice (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) {b₁ b₂ : B → G → ℝ} (hpre : prePrice i b₁ = prePrice i b₂) :
    assocBestResponseSupport M i b₁ = assocBestResponseSupport M i b₂ := by
  ext j; simp [assocBestResponse_congr_prePrice M i hpre]

@[simp]
theorem assocBestResponseSupport_update_self (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (b'_i : G → ℝ) :
    assocBestResponseSupport M i (Function.update b i b'_i) = assocBestResponseSupport M i b :=
  assocBestResponseSupport_congr_prePrice M i (funext (prePrice_update_self i b b'_i))

/-- Player `i`'s best-response support is nonempty since `∑ j, b^*_{ij} = B_i > 0`. -/
theorem assocBestResponseSupport_nonempty (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : (assocBestResponseSupport M i b).Nonempty := by
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∑ j, assocBestResponse M i b j = 0 := Finset.sum_eq_zero fun j _ ↦
    le_antisymm (not_lt.mp fun hpos ↦ Finset.notMem_empty j
      (hempty ▸ mem_assocBestResponseSupport_iff.mpr hpos)) (hbs.1 j)
  linarith [hbs.2.1, M.budget_pos i]

/-- Under nonnegative pre-prices, `j ∈ assocBestResponseSupport M i b` iff `c^* * θ_{ij} < a_{ij}`.
-/
theorem mem_assocBestResponseSupport_iff_lt (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {j : G} :
    j ∈ assocBestResponseSupport M i b ↔
      bestResponseThreshold M i b * prePrice i b j < M.val i j :=
  mem_assocBestResponseSupport_iff.trans (Set.ext_iff.mp (assocBestResponse_support_eq M hθ) j)

/-- Subset bang-per-buck ratio $c_s = (\sum_{j \in s} a_{ij}) / (B_i + \sum_{j \in s} \theta_{ij})$.
-/
noncomputable def subsetBangPerBuck (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (s : Finset G) : ℝ :=
  (∑ j ∈ s, M.val i j) / (M.budget i + ∑ j ∈ s, prePrice i b j)

theorem subsetBangPerBuck_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (s : Finset G) :
    subsetBangPerBuck M i b s =
      (∑ j ∈ s, M.val i j) / (M.budget i + ∑ j ∈ s, prePrice i b j) := by rfl

@[simp]
theorem subsetBangPerBuck_empty (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : subsetBangPerBuck M i b ∅ = 0 := by simp [subsetBangPerBuck]

theorem subsetBangPerBuck_congr_prePrice (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    {b₁ b₂ : B → G → ℝ} (hpre : prePrice i b₁ = prePrice i b₂) (s : Finset G) :
    subsetBangPerBuck M i b₁ s = subsetBangPerBuck M i b₂ s := by simp [subsetBangPerBuck, hpre]

@[simp]
theorem subsetBangPerBuck_update_self (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (b'_i : G → ℝ) (s : Finset G) :
    subsetBangPerBuck M i (Function.update b i b'_i) s = subsetBangPerBuck M i b s :=
  subsetBangPerBuck_congr_prePrice M i (funext (prePrice_update_self i b b'_i)) s

private lemma budget_add_sum_prePrice_pos (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (s : Finset G) :
    0 < M.budget i + ∑ j ∈ s, prePrice i b j :=
  add_pos_of_pos_of_nonneg (M.budget_pos i) (Finset.sum_nonneg fun j _ ↦ hθ j)

private lemma sum_assocBestResponse_on_support (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) (b : B → G → ℝ) :
    ∑ j ∈ assocBestResponseSupport M i b, assocBestResponse M i b j = M.budget i := by
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  rw [← hbs.2.1]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_assocBestResponseSupport_iff, not_lt] at hj; exact le_antisymm hj (hbs.1 j)

private lemma sum_val_le_threshold_mul (M : LinearFisherMarket B G) [DecidableEq B]
    [DecidableEq G] {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (s : Finset G) :
    ∑ j ∈ s, M.val i j ≤ bestResponseThreshold M i b * (∑ j ∈ s, prePrice i b j) +
      bestResponseThreshold M i b *
        ∑ j ∈ s ∩ assocBestResponseSupport M i b, assocBestResponse M i b j := by
  set sStar := assocBestResponseSupport M i b
  have h1 : ∀ j ∈ s ∩ sStar, M.val i j = bestResponseThreshold M i b * prePrice i b j +
      bestResponseThreshold M i b * assocBestResponse M i b j := fun j hj ↦ by
    have hbj := mem_assocBestResponseSupport_iff.mp (Finset.mem_inter.mp hj).2
    linarith [(div_eq_iff (add_pos_of_nonneg_of_pos (hθ j) hbj).ne').mp
      (assocBestResponse_bangPerBuck_eq M hθ hbj)]
  have h2 : ∀ j ∈ s \ sStar, M.val i j ≤ bestResponseThreshold M i b * prePrice i b j :=
    fun j hj ↦ not_lt.mp
      ((mem_assocBestResponseSupport_iff_lt M hθ).not.mp (Finset.mem_sdiff.mp hj).2)
  have hdisj := Finset.disjoint_sdiff_inter s sStar
  conv_lhs => rw [← Finset.sdiff_union_inter s sStar, Finset.sum_union hdisj]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdiff := Finset.sum_le_sum h2; rw [← Finset.mul_sum] at hdiff
  have hpre := Finset.sum_union hdisj (f := prePrice i b)
  rw [Finset.sdiff_union_inter] at hpre; rw [hpre, mul_add]; linarith

/-- The bang-per-buck threshold equals `subsetBangPerBuck M i b (assocBestResponseSupport M i b)`.
-/
theorem bestResponseThreshold_eq_subsetBangPerBuck (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    bestResponseThreshold M i b = subsetBangPerBuck M i b (assocBestResponseSupport M i b) := by
  set sStar := assocBestResponseSupport M i b
  rw [subsetBangPerBuck_def, eq_div_iff (budget_add_sum_prePrice_pos M hθ sStar).ne',
    ← sum_assocBestResponse_on_support M i b, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
  have hbj := mem_assocBestResponseSupport_iff.mp hj
  rw [(div_eq_iff (add_pos_of_nonneg_of_pos (hθ j) hbj).ne').mp
    (assocBestResponse_bangPerBuck_eq M hθ hbj)]; ring

/-- Every good subset `s` has `subsetBangPerBuck M i b s ≤ bestResponseThreshold M i b`. -/
theorem subsetBangPerBuck_le_bestResponseThreshold (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (s : Finset G) :
    subsetBangPerBuck M i b s ≤ bestResponseThreshold M i b := by
  classical
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  rw [subsetBangPerBuck_def, div_le_iff₀ (budget_add_sum_prePrice_pos M hθ s)]
  have hsub_bud : ∑ j ∈ s ∩ assocBestResponseSupport M i b, assocBestResponse M i b j ≤
      M.budget i := sum_assocBestResponse_on_support M i b ▸
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ hbs.1 j
  nlinarith [sum_val_le_threshold_mul M hθ s, bestResponseThreshold_pos M i b]

/-- Strict subset-bang-per-buck inequality: if `¬ (assocBestResponseSupport M i b ⊆ s)`, then
`subsetBangPerBuck M i b s < bestResponseThreshold M i b`. -/
theorem subsetBangPerBuck_lt_of_not_subset (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (s : Finset G)
    (hnot : ¬ (assocBestResponseSupport M i b ⊆ s)) :
    subsetBangPerBuck M i b s < bestResponseThreshold M i b := by
  classical
  set sStar := assocBestResponseSupport M i b
  obtain ⟨j₀, hj₀_star, hj₀_not_s⟩ := Finset.not_subset.mp hnot
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  rw [subsetBangPerBuck_def, div_lt_iff₀ (budget_add_sum_prePrice_pos M hθ s)]
  have hle_er : ∑ j ∈ s ∩ sStar, assocBestResponse M i b j ≤
      ∑ j ∈ sStar.erase j₀, assocBestResponse M i b j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hj₀_not_s (h ▸ (Finset.mem_inter.mp hj).1), (Finset.mem_inter.mp hj).2⟩)
      fun j _ _ ↦ hbs.1 j
  have hlt_bud : ∑ j ∈ s ∩ sStar, assocBestResponse M i b j < M.budget i := by
    linarith [sum_assocBestResponse_on_support M i b,
      Finset.add_sum_erase sStar (assocBestResponse M i b) hj₀_star,
      mem_assocBestResponseSupport_iff.mp hj₀_star]
  nlinarith [sum_val_le_threshold_mul M hθ s, bestResponseThreshold_pos M i b]

/-- Variational characterization: `bestResponseThreshold M i b` equals the maximum of
`subsetBangPerBuck M i b s` over all subsets `s : Finset G`. -/
theorem bestResponseThreshold_eq_sup'_subsetBangPerBuck (M : LinearFisherMarket B G)
    [DecidableEq B] {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    bestResponseThreshold M i b =
      Finset.univ.sup' Finset.univ_nonempty (subsetBangPerBuck M i b) :=
  le_antisymm (bestResponseThreshold_eq_subsetBangPerBuck M hθ ▸
    Finset.le_sup' (subsetBangPerBuck M i b) (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun s _ ↦ subsetBangPerBuck_le_bestResponseThreshold M hθ s)

end SubsetBangPerBuck

/-! ### 2. Continuity of Best-Response Functions -/

section BestResponseContinuity

variable {B G : Type*} [Fintype B] [Fintype G]

omit [Fintype G] in
private lemma continuous_prePrice_apply [DecidableEq B] (i : B) (j : G) :
    Continuous fun b : B → G → ℝ ↦ prePrice i b j := by simp_rw [prePrice_def]; fun_prop

private lemma continuousOn_subsetBangPerBuck (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (s : Finset G) :
    ContinuousOn (fun b ↦ subsetBangPerBuck M i b s)
      {b : B → G → ℝ | ∀ j, 0 ≤ prePrice i b j} := by
  simp_rw [subsetBangPerBuck_def]
  have hden : Continuous fun b : B → G → ℝ ↦ M.budget i + ∑ j ∈ s, prePrice i b j := by
    have := fun j : G ↦ continuous_prePrice_apply (B := B) i j; fun_prop
  exact continuousOn_const.div hden.continuousOn
    fun _ hb ↦ (budget_add_sum_prePrice_pos M hb s).ne'

/-- Continuity of `bestResponseThreshold M i` on nonnegative pre-price bid profiles
`{b | ∀ j, 0 ≤ prePrice i b j}`. -/
theorem continuousOn_bestResponseThreshold (M : LinearFisherMarket B G) [DecidableEq B] (i : B) :
    ContinuousOn (bestResponseThreshold M i) {b : B → G → ℝ | ∀ j, 0 ≤ prePrice i b j} :=
  (ContinuousOn.finset_sup' (s := (Finset.univ : Finset (Finset G))) Finset.univ_nonempty
    (f := fun s b ↦ subsetBangPerBuck M i b s)
    (fun s _ ↦ continuousOn_subsetBangPerBuck M i s)).congr fun b hb ↦ by
      rw [bestResponseThreshold_eq_sup'_subsetBangPerBuck M hb, Finset.sup'_apply]

/-- Continuity of `assocBestResponse M i` on nonnegative pre-price bid profiles
`{b | ∀ j, 0 ≤ prePrice i b j}`. -/
theorem continuousOn_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] (i : B) :
    ContinuousOn (assocBestResponse M i) {b : B → G → ℝ | ∀ j, 0 ≤ prePrice i b j} :=
  continuousOn_pi.mpr fun j ↦
    (((continuousOn_const.div (continuousOn_bestResponseThreshold M i)
      fun _ _ ↦ (bestResponseThreshold_pos M i _).ne').sub
        (continuous_prePrice_apply i j).continuousOn).sup continuousOn_const).congr
      fun _ hb ↦ assocBestResponse_apply_eq_max M hb j

private lemma bidProfileSet_subset_nonneg_prePrice (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) : bidProfileSet M ⊆ {b : B → G → ℝ | ∀ j, 0 ≤ prePrice i b j} :=
  fun _ hb j ↦ Finset.sum_nonneg fun k _ ↦ (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb k)).1 j

private lemma effectiveBidProfileSet_subset_nonneg_prePrice (M : LinearFisherMarket B G)
    [DecidableEq B] (i : B) :
    effectiveBidProfileSet M ⊆ {b : B → G → ℝ | ∀ j, 0 ≤ prePrice i b j} := fun _ hb ↦
  bidProfileSet_subset_nonneg_prePrice M i (mem_bidProfileSet_iff.mpr fun k ↦
    effectiveBidSet_subset_bidSet M k (mem_effectiveBidProfileSet_iff.mp hb k))

/-- Continuity of `bestResponseThreshold M i` on `effectiveBidProfileSet M`. -/
theorem continuousOn_bestResponseThreshold_effectiveBidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] (i : B) :
    ContinuousOn (bestResponseThreshold M i) (effectiveBidProfileSet M) :=
  (continuousOn_bestResponseThreshold M i).mono
    (effectiveBidProfileSet_subset_nonneg_prePrice M i)

/-- Continuity of `bestResponseThreshold M i` on `bidProfileSet M`. -/
theorem continuousOn_bestResponseThreshold_bidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] (i : B) : ContinuousOn (bestResponseThreshold M i) (bidProfileSet M) :=
  (continuousOn_bestResponseThreshold M i).mono (bidProfileSet_subset_nonneg_prePrice M i)

/-- Continuity of `assocBestResponse M i` on `effectiveBidProfileSet M`. -/
theorem continuousOn_assocBestResponse_effectiveBidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] (i : B) : ContinuousOn (assocBestResponse M i) (effectiveBidProfileSet M) :=
  (continuousOn_assocBestResponse M i).mono (effectiveBidProfileSet_subset_nonneg_prePrice M i)

/-- Continuity of `assocBestResponse M i` on `bidProfileSet M`. -/
theorem continuousOn_assocBestResponse_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) : ContinuousOn (assocBestResponse M i) (bidProfileSet M) :=
  (continuousOn_assocBestResponse M i).mono (bidProfileSet_subset_nonneg_prePrice M i)

end BestResponseContinuity

/-! ### 3. Algorithm 1 and Efficient Best-Response Computation -/

section EfficientBestResponse

/-- Linear-scan prefix accumulator computing the maximum subset bang-per-buck threshold along a
sorted list of goods. -/
noncomputable def algFindCStarLoop {G : Type*} (B_i : ℝ) (a θ : G → ℝ) :
    List G → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | [], acc => acc
  | j :: rest, (accA, accΘ, cStar) =>
      let accA' := accA + a j
      let accΘ' := accΘ + θ j
      algFindCStarLoop B_i a θ rest (accA', accΘ', max cStar (accA' / (B_i + accΘ')))

@[simp]
theorem algFindCStarLoop_nil {G : Type*} (B_i : ℝ) (a θ : G → ℝ) (acc : ℝ × ℝ × ℝ) :
    algFindCStarLoop B_i a θ [] acc = acc := by rfl

@[simp]
theorem algFindCStarLoop_cons {G : Type*} (B_i : ℝ) (a θ : G → ℝ) (j : G) (rest : List G)
    (accA accΘ cStar : ℝ) :
    algFindCStarLoop B_i a θ (j :: rest) (accA, accΘ, cStar) =
      algFindCStarLoop B_i a θ rest
        (accA + a j, accΘ + θ j, max cStar ((accA + a j) / (B_i + (accΘ + θ j)))) := by rfl

private lemma algFindCStarLoop_le_iff {G : Type*} (B_i : ℝ) (a θ : G → ℝ) :
    ∀ (L : List G) (accA accΘ cStar U : ℝ),
      (algFindCStarLoop B_i a θ L (accA, accΘ, cStar)).2.2 ≤ U ↔
        cStar ≤ U ∧ ∀ k, 1 ≤ k → k ≤ L.length →
          (accA + ((L.take k).map a).sum) / (B_i + (accΘ + ((L.take k).map θ).sum)) ≤ U
  | [], _, _, _, _ => by simp; omega
  | j :: rest, accA, accΘ, cStar, U => by
      rw [algFindCStarLoop_cons, algFindCStarLoop_le_iff B_i a θ rest, max_le_iff]
      refine ⟨fun ⟨⟨hc, h1⟩, hrest⟩ ↦ ⟨hc, fun k hk1 hkl ↦ ?_⟩,
        fun ⟨hc, hall⟩ ↦ ⟨⟨hc, by simpa using hall 1 le_rfl (by simp)⟩, fun m hm1 hml ↦ ?_⟩⟩
      · rcases k with _ | _ | m
        · omega
        · simpa using h1
        · simp only [List.length_cons, Nat.add_le_add_iff_right] at hkl
          simpa [List.take_succ_cons, add_assoc] using hrest (m + 1) (Nat.succ_pos m) hkl
      · simpa [List.take_succ_cons, add_assoc] using
          hall (m + 1) (by omega) (by simp only [List.length_cons]; omega)

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Descending bang-per-buck preorder on goods, placing zero-pre-price goods first sorted by
descending valuation. -/
def goodBangPerBuckLe (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ)
    (j k : G) : Prop :=
  (prePrice i b j = 0 ∧ (0 < prePrice i b k ∨ M.val i k ≤ M.val i j)) ∨
    (0 < prePrice i b j ∧ 0 < prePrice i b k ∧
      M.val i k * prePrice i b j ≤ M.val i j * prePrice i b k)

theorem goodBangPerBuckLe_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ)
    (j k : G) :
    goodBangPerBuckLe M i b j k =
      ((prePrice i b j = 0 ∧ (0 < prePrice i b k ∨ M.val i k ≤ M.val i j)) ∨
        (0 < prePrice i b j ∧ 0 < prePrice i b k ∧
          M.val i k * prePrice i b j ≤ M.val i j * prePrice i b k)) := by rfl

/-- Totality of `goodBangPerBuckLe` under nonnegative pre-prices. -/
theorem goodBangPerBuckLe_total (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (j k : G) :
    goodBangPerBuckLe M i b j k ∨ goodBangPerBuckLe M i b k j := by
  rcases (hθ j).eq_or_lt with hθj0 | hθj_pos <;> rcases (hθ k).eq_or_lt with hθk0 | hθk_pos
  · exact (le_total (M.val i k) (M.val i j)).imp
      (fun h ↦ Or.inl ⟨hθj0.symm, Or.inr h⟩) (fun h ↦ Or.inl ⟨hθk0.symm, Or.inr h⟩)
  · exact Or.inl (Or.inl ⟨hθj0.symm, Or.inl hθk_pos⟩)
  · exact Or.inr (Or.inl ⟨hθk0.symm, Or.inl hθj_pos⟩)
  · exact (le_total (M.val i k * prePrice i b j) (M.val i j * prePrice i b k)).imp
      (fun h ↦ Or.inr ⟨hθj_pos, hθk_pos, h⟩) (fun h ↦ Or.inr ⟨hθk_pos, hθj_pos, h⟩)

/-- Reflexivity of `goodBangPerBuckLe` under nonnegative pre-prices. -/
theorem goodBangPerBuckLe_refl (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (j : G) : goodBangPerBuckLe M i b j j :=
  or_self_iff.mp (goodBangPerBuckLe_total M hθ j j)

/-- Transitivity of `goodBangPerBuckLe` under nonnegative pre-prices. -/
theorem goodBangPerBuckLe_trans (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} {j k l : G} (hjk : goodBangPerBuckLe M i b j k)
    (hkl : goodBangPerBuckLe M i b k l) : goodBangPerBuckLe M i b j l := by
  rcases hjk with ⟨hθj0, hθk_pos | hval_kj⟩ | ⟨hθj_pos, hθk_pos, hmul_jk⟩
  · rcases hkl with ⟨hθk0, _⟩ | ⟨_, hθl_pos, _⟩
    · linarith
    · exact Or.inl ⟨hθj0, Or.inl hθl_pos⟩
  · rcases hkl with ⟨_, hθl_pos | hval_lk⟩ | ⟨_, hθl_pos, _⟩
    · exact Or.inl ⟨hθj0, Or.inl hθl_pos⟩
    · exact Or.inl ⟨hθj0, Or.inr (hval_lk.trans hval_kj)⟩
    · exact Or.inl ⟨hθj0, Or.inl hθl_pos⟩
  · rcases hkl with ⟨hθk0, _⟩ | ⟨_, hθl_pos, hmul_kl⟩
    · linarith
    · refine Or.inr ⟨hθj_pos, hθl_pos, le_of_mul_le_mul_right ?_ hθk_pos⟩
      linarith [mul_le_mul_of_nonneg_right hmul_kl hθj_pos.le,
        mul_le_mul_of_nonneg_right hmul_jk hθl_pos.le]

/-- Goods sorted in descending bang-per-buck order via `List.mergeSort`. -/
noncomputable def algSortedGoods (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : List G := by
  classical
  exact (Finset.univ : Finset G).toList.mergeSort fun j k ↦ decide (goodBangPerBuckLe M i b j k)

theorem algSortedGoods_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ)
    [DecidableRel (goodBangPerBuckLe M i b)] :
    algSortedGoods M i b = (Finset.univ : Finset G).toList.mergeSort fun j k ↦
      decide (goodBangPerBuckLe M i b j k) := by dsimp [algSortedGoods]; congr 1; ext j k; simp

theorem algSortedGoods_perm (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ) :
    (algSortedGoods M i b).Perm (Finset.univ : Finset G).toList := by
  classical
  rw [algSortedGoods_def]; exact List.mergeSort_perm _ _

theorem algSortedGoods_length (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : (algSortedGoods M i b).length = Fintype.card G := by
  classical
  rw [algSortedGoods_def, List.length_mergeSort, Finset.length_toList, Finset.card_univ]

theorem algSortedGoods_nodup (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : (algSortedGoods M i b).Nodup :=
  (algSortedGoods_perm M i b).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_algSortedGoods (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ)
    (j : G) : j ∈ algSortedGoods M i b :=
  (algSortedGoods_perm M i b).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ j))

theorem algSortedGoods_pairwise (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    (algSortedGoods M i b).Pairwise (goodBangPerBuckLe M i b) := by
  classical
  rw [algSortedGoods_def]
  exact (List.pairwise_mergeSort (le := fun j k ↦ decide (goodBangPerBuckLe M i b j k))
    (fun _ _ _ hjk hkl ↦ decide_eq_true_eq.mpr
      (goodBangPerBuckLe_trans M (decide_eq_true_eq.mp hjk) (decide_eq_true_eq.mp hkl)))
    (fun j k ↦ by rcases goodBangPerBuckLe_total M hθ j k with h | h <;> simp [h]) _).imp
    fun h ↦ decide_eq_true_eq.mp h

/-- Sorted prefix-scan computation of the best-response bang-per-buck threshold via
`List.mergeSort` and a single linear scan. -/
noncomputable def algFindCStar (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : ℝ :=
  (algFindCStarLoop (M.budget i) (M.val i) (prePrice i b) (algSortedGoods M i b) (0, 0, 0)).2.2

theorem algFindCStar_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ) :
    algFindCStar M i b = (algFindCStarLoop (M.budget i) (M.val i) (prePrice i b)
      (algSortedGoods M i b) (0, 0, 0)).2.2 := by rfl

/-- Best-response bid vector computed directly from `algFindCStar` via water-filling. -/
noncomputable def algBestResponse (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (j : G) : ℝ :=
  max (M.val i j / algFindCStar M i b - prePrice i b j) 0

theorem algBestResponse_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ) :
    algBestResponse M i b = fun j ↦ max (M.val i j / algFindCStar M i b - prePrice i b j) 0 := by
  rfl

@[simp]
theorem algBestResponse_apply (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (j : G) :
    algBestResponse M i b j = max (M.val i j / algFindCStar M i b - prePrice i b j) 0 := by rfl

/-- There exists a nonempty prefix of `algSortedGoods M i b` whose `subsetBangPerBuck` equals
`bestResponseThreshold M i b`. -/
theorem exists_prefix_subsetBangPerBuck_eq_bestResponseThreshold (M : LinearFisherMarket B G)
    [DecidableEq B] [DecidableEq G] {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    ∃ k, 1 ≤ k ∧ k ≤ (algSortedGoods M i b).length ∧
      subsetBangPerBuck M i b ((algSortedGoods M i b).take k).toFinset =
        bestResponseThreshold M i b := by
  classical
  set L := algSortedGoods M i b; set sStar := assocBestResponseSupport M i b
  obtain ⟨j_wit, hj_wit⟩ := assocBestResponseSupport_nonempty M i b
  obtain ⟨n_wit, hn_wit_lt, hn_wit_eq⟩ := List.mem_iff_getElem.mp (mem_algSortedGoods M i b j_wit)
  let idxSet : Finset (Fin L.length) := Finset.univ.filter fun n ↦ L[n.1] ∈ sStar
  have hidx_ne : idxSet.Nonempty :=
    ⟨⟨n_wit, hn_wit_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_wit_eq ▸ hj_wit⟩⟩
  let idx : Fin L.length := idxSet.max' hidx_ne
  have hidx_mem : L[idx.1] ∈ sStar := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
  let P : Finset G := (L.take (idx.1 + 1)).toFinset
  refine ⟨idx.1 + 1, by omega, by omega, ?_⟩
  have hsub : sStar ⊆ P := fun j hj ↦ by
    obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.mp (mem_algSortedGoods M i b j)
    have hm_idx :=
      Finset.le_max' idxSet ⟨m, hm_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hlen_take : m < (L.take (idx.1 + 1)).length := by
      rw [List.length_take_of_le (by omega : idx.1 + 1 ≤ L.length)]
      exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hm_idx)
    exact List.mem_toFinset.mpr ((List.getElem_take (h := hlen_take)) ▸ List.getElem_mem hlen_take)
  have hzero_diff : ∀ k ∈ P \ sStar, M.val i k = 0 ∧ prePrice i b k = 0 := fun k hk ↦ by
    obtain ⟨hk_P, hk_not_s⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨m, hm_take, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hk_P)
    have hm_lt_L : m < L.length := lt_of_lt_of_le hm_take (List.length_take_le' _ _)
    rw [List.getElem_take] at hk_not_s ⊢
    have hm_le_idx : m ≤ idx.1 := by
      rw [List.length_take_of_le (by omega : idx.1 + 1 ≤ L.length)] at hm_take; omega
    have hord := (List.pairwise_iff_getElem.mp (algSortedGoods_pairwise M hθ)) m idx.1 hm_lt_L
      idx.2 (lt_of_le_of_ne hm_le_idx fun heq ↦ hk_not_s (heq ▸ hidx_mem))
    have hj_lt := (mem_assocBestResponseSupport_iff_lt M hθ).mp hidx_mem
    have hk_ge := not_lt.mp ((mem_assocBestResponseSupport_iff_lt M hθ).not.mp hk_not_s)
    rcases hord with ⟨hθk0, _⟩ | ⟨hθk_pos, hθj_pos, hmul⟩
    · rw [hθk0, mul_zero] at hk_ge
      exact ⟨le_antisymm hk_ge (M.val_nonneg i L[m]), hθk0⟩
    · exfalso; linarith [mul_lt_mul_of_pos_right hj_lt hθk_pos,
        mul_le_mul_of_nonneg_right hk_ge hθj_pos.le]
  rw [bestResponseThreshold_eq_subsetBangPerBuck M hθ, subsetBangPerBuck_def, subsetBangPerBuck_def,
    ← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun k hk ↦ (hzero_diff k hk).1, zero_add,
    ← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun k hk ↦ (hzero_diff k hk).2, zero_add]

/-- The sorted prefix-scan threshold `algFindCStar M i b` equals `bestResponseThreshold M i b`. -/
theorem algFindCStar_eq_bestResponseThreshold (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    algFindCStar M i b = bestResponseThreshold M i b := by
  classical
  set L := algSortedGoods M i b
  have hpref_eq : ∀ k, ((0 : ℝ) + ((L.take k).map (M.val i)).sum) /
      (M.budget i + ((0 : ℝ) + ((L.take k).map (prePrice i b)).sum)) =
      subsetBangPerBuck M i b (L.take k).toFinset := fun k ↦ by
    have hnd := (algSortedGoods_nodup M i b).sublist (List.take_sublist k L)
    simp only [zero_add, ← List.sum_toFinset _ hnd, subsetBangPerBuck_def]
  refine le_antisymm ((algFindCStarLoop_le_iff _ _ _ L 0 0 0 _).mpr
    ⟨(bestResponseThreshold_pos M i b).le, fun k _ _ ↦
      hpref_eq k ▸ subsetBangPerBuck_le_bestResponseThreshold M hθ _⟩) ?_
  obtain ⟨k, hk1, hkl, hkeq⟩ := exists_prefix_subsetBangPerBuck_eq_bestResponseThreshold M hθ
  exact hkeq ▸ hpref_eq k ▸ ((algFindCStarLoop_le_iff _ _ _ L 0 0 0 _).mp le_rfl).2 k hk1 hkl

/-- The water-filling output `algBestResponse M i b` equals `assocBestResponse M i b`. -/
theorem algBestResponse_eq_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    algBestResponse M i b = assocBestResponse M i b := by
  ext j; rw [algBestResponse_apply, algFindCStar_eq_bestResponseThreshold M hθ,
    assocBestResponse_apply_eq_max M hθ j]

end EfficientBestResponse

/-! ### 4. Compactness and Cluster-Point Helpers -/

section CompactClusterHelpers

private lemma mapClusterPt_mem_of_isClosed {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) {u : ℕ → X} (hu : ∀ t, u t ∈ K) {x : X}
    (hx : MapClusterPt x Filter.atTop u) : x ∈ K := by
  by_contra hxK
  exact mapClusterPt_iff_frequently.mp hx Kᶜ (hK.isOpen_compl.mem_nhds hxK)
    (Filter.Eventually.of_forall fun t ↦ not_not.mpr (hu t))

private lemma tendsto_of_compact_of_mapClusterPt_apply {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {u : ℕ → X}
    (hu : ∀ t, u t ∈ K) {f : X → Y} (hf : ContinuousOn f K) {y₀ : Y}
    (hpt : ∀ x ∈ K, MapClusterPt x Filter.atTop u → f x = y₀) :
    Filter.Tendsto (fun t ↦ f (u t)) Filter.atTop (nhds y₀) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨x, hxK, ms, hms, hconv⟩ := hK.tendsto_subseq fun n ↦ hu (ns n)
  have hcl : MapClusterPt x Filter.atTop u :=
    ((mapClusterPt_comp (u := u) (φ := fun n ↦ ns (ms n))).mp hconv.mapClusterPt).mono
      (hns.comp hms.tendsto_atTop)
  exact ⟨ms, hpt x hxK hcl ▸ (hf x hxK).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv
      (Filter.Eventually.of_forall fun n ↦ hu (ns (ms n))))⟩

private lemma eq_of_mapClusterPt_of_tendsto_comp {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} {u : ℕ → X} (hu : ∀ t, u t ∈ K) {w : X} (hw_K : w ∈ K)
    (hw_cl : MapClusterPt w Filter.atTop u) {g : X → ℝ} (hg : ContinuousOn g K) {L : ℝ}
    (hconv : Filter.Tendsto (fun t ↦ g (u t)) Filter.atTop (nhds L)) : g w = L := by
  obtain ⟨φ, hφ, hsub⟩ := Filter.subseq_tendsto_of_neBot hw_cl
  exact tendsto_nhds_unique ((hg w hw_K).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
      (Filter.Eventually.of_forall fun n ↦ hu (φ n)))) (hconv.comp hφ.tendsto_atTop)

end CompactClusterHelpers

/-! ### 5. Sequential Best-Response Dynamics -/

section SequentialBestResponse

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Single-player sequential best-response update step in $\tilde{G}$. -/
noncomputable def brStep (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : B → G → ℝ :=
  Function.update b i (assocBestResponse M i b)

theorem brStep_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ) :
    brStep M i b = Function.update b i (assocBestResponse M i b) := by rfl

@[simp]
theorem brStep_apply_self (M : LinearFisherMarket B G) [DecidableEq B] (i : B) (b : B → G → ℝ) :
    brStep M i b i = assocBestResponse M i b := by rw [brStep_def, Function.update_self]

theorem brStep_apply_ne (M : LinearFisherMarket B G) [DecidableEq B] {i k : B} (hki : k ≠ i)
    (b : B → G → ℝ) : brStep M i b k = b k := by rw [brStep_def, Function.update_of_ne hki]

/-- Sequential best-response trajectory starting from `b₀` under schedule `sched : ℕ → B`. -/
noncomputable def brTrajectory (M : LinearFisherMarket B G) [DecidableEq B] (sched : ℕ → B)
    (b₀ : B → G → ℝ) : ℕ → B → G → ℝ
  | 0 => b₀
  | t + 1 => brStep M (sched t) (brTrajectory M sched b₀ t)

@[simp]
theorem brTrajectory_zero (M : LinearFisherMarket B G) [DecidableEq B] (sched : ℕ → B)
    (b₀ : B → G → ℝ) : brTrajectory M sched b₀ 0 = b₀ := by rfl

@[simp]
theorem brTrajectory_succ (M : LinearFisherMarket B G) [DecidableEq B] (sched : ℕ → B)
    (b₀ : B → G → ℝ) (t : ℕ) :
    brTrajectory M sched b₀ (t + 1) = brStep M (sched t) (brTrajectory M sched b₀ t) := by rfl

/-- `brStep M i` preserves `effectiveBidProfileSet M`. -/
theorem brStep_mem_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    brStep M i b ∈ effectiveBidProfileSet M := by
  rw [mem_effectiveBidProfileSet_iff]; intro k; by_cases hki : k = i
  · subst hki; rw [brStep_apply_self]; exact assocBestResponse_mem_effectiveBidSet M k b
  · rw [brStep_apply_ne M hki]; exact mem_effectiveBidProfileSet_iff.mp hb k

/-- Every iterate of `brTrajectory` starting in `effectiveBidProfileSet M` stays inside it. -/
theorem brTrajectory_mem_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (sched : ℕ → B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) (t : ℕ) :
    brTrajectory M sched b₀ t ∈ effectiveBidProfileSet M := by
  induction t with
  | zero => exact hb₀
  | succ _ ih => exact brStep_mem_effectiveBidProfileSet M _ ih

/-- Every `brStep` weakly increases `potentialPhi M` on `effectiveBidProfileSet M`. -/
theorem potentialPhi_le_brStep (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M b ≤ potentialPhi M (brStep M i b) := by
  have hle := isMaxOn_iff.mp (isMaxOn_assocBestResponse M
    (effectiveBidProfileSet_subset_nonneg_prePrice M i hb)) (b i)
    (mem_effectiveBidProfileSet_iff.mp hb i)
  rw [Function.update_eq_self] at hle
  rw [brStep_def]; linarith [associatedUtility_update_sub M b i (assocBestResponse M i b)]

/-- `potentialPhi` is monotonically nondecreasing along `brTrajectory`. -/
theorem monotone_potentialPhi_brTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    (sched : ℕ → B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Monotone (fun t ↦ potentialPhi M (brTrajectory M sched b₀ t)) :=
  monotone_nat_of_le_succ fun t ↦
    potentialPhi_le_brStep M (sched t) (brTrajectory_mem_effectiveBidProfileSet M sched hb₀ t)

/-- Step differences `brTrajectory M sched b₀ (t + 1) - brTrajectory M sched b₀ t` converge to `0`
via quantitative strong concavity of `potentialPhi` at best responses. -/
theorem tendsto_brTrajectory_succ_sub (M : LinearFisherMarket B G) [DecidableEq B] (sched : ℕ → B)
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Filter.Tendsto (fun t ↦ brTrajectory M sched b₀ (t + 1) - brTrajectory M sched b₀ t)
      Filter.atTop (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have : Nonempty B := ⟨k⟩
  have hB_pos : 0 < totalBudget M := totalBudget_pos M
  let u := brTrajectory M sched b₀
  have hu_succ : ∀ t, u (t + 1) = brStep M (sched t) (u t) := brTrajectory_succ M sched b₀
  have hconv : Filter.Tendsto (fun t ↦ potentialPhi M (u t)) Filter.atTop _ :=
    tendsto_atTop_ciSup (monotone_potentialPhi_brTrajectory M sched hb₀)
      ⟨potentialPhiMax M, Set.forall_mem_range.mpr fun t ↦
        potentialPhi_le_potentialPhiMax M (brTrajectory_mem_effectiveBidProfileSet M sched hb₀ t)⟩
  have hphi_sub : Filter.Tendsto (fun t ↦ potentialPhi M (u (t + 1)) - potentialPhi M (u t))
      Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun t ↦ potentialPhi M (u (t + 1))) Filter.atTop _ :=
      hconv.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [sub_self] using hshift.sub hconv
  have hsq_le : ∀ t, (u (t + 1) k j - u t k j) ^ 2 ≤
      (2 * totalBudget M) * (potentialPhi M (u (t + 1)) - potentialPhi M (u t)) := fun t ↦ by
    have hut := brTrajectory_mem_effectiveBidProfileSet M sched hb₀ t
    have hsc := potentialPhi_bestResponse_strongConcave_bound M hut
      (assocBestResponse_mem_effectiveBidSet M (sched t) (u t))
      (isMaxOn_assocBestResponse M (effectiveBidProfileSet_subset_nonneg_prePrice M _ hut))
    have hsum_le : ∑ l, (assocBestResponse M (sched t) (u t) l - u t (sched t) l) ^ 2 ≤
        (2 * totalBudget M) * (potentialPhi M (u (t + 1)) - potentialPhi M (u t)) := by
      rw [hu_succ, brStep_def]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * totalBudget M)).mp
        (inv_mul_eq_div (2 * totalBudget M) _ ▸ hsc)]
    refine le_trans ?_ hsum_le
    by_cases hks : k = sched t
    · subst hks; rw [hu_succ, brStep_apply_self]
      exact Finset.single_le_sum (f := fun l ↦ (assocBestResponse M _ (u t) l - u t _ l) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    · rw [hu_succ, brStep_apply_ne M hks, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using hphi_sub.const_mul (2 * totalBudget M)) (fun _ ↦ sq_nonneg _) hsq_le
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

private lemma tendsto_brTrajectory_add_sub (M : LinearFisherMarket B G) [DecidableEq B]
    (sched : ℕ → B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) (d : ℕ) :
    Filter.Tendsto (fun t ↦ brTrajectory M sched b₀ (t + d) - brTrajectory M sched b₀ t)
      Filter.atTop (nhds 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : Filter.Tendsto
          (fun t ↦ brTrajectory M sched b₀ (t + d + 1) - brTrajectory M sched b₀ (t + d))
          Filter.atTop (nhds 0) :=
        (tendsto_brTrajectory_succ_sub M sched hb₀).comp (Filter.tendsto_add_atTop_nat d)
      have hsum : Filter.Tendsto
          (fun t ↦ (brTrajectory M sched b₀ (t + d + 1) - brTrajectory M sched b₀ (t + d)) +
            (brTrajectory M sched b₀ (t + d) - brTrajectory M sched b₀ t))
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using hstep.add ih
      refine hsum.congr fun t ↦ ?_
      rw [Nat.add_assoc]; exact sub_add_sub_cancel _ _ _

private lemma isMarketEquilibriumBid_of_mapClusterPt_brTrajectory (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {w : B → G → ℝ}
    (hw_cl : MapClusterPt w Filter.atTop (brTrajectory M sched b₀)) :
    IsMarketEquilibriumBid M w := by
  let u := brTrajectory M sched b₀
  have hw_eff : w ∈ effectiveBidProfileSet M :=
    mapClusterPt_mem_of_isClosed (isCompact_effectiveBidProfileSet M).isClosed
      (brTrajectory_mem_effectiveBidProfileSet M sched hb₀) hw_cl
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := Filter.subseq_tendsto_of_neBot hw_cl
  rw [← isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid M,
    GameTheory.isNashEquilibriumOn_iff]
  refine ⟨mem_effectiveBidProfileSet_iff.mp hw_eff, fun i y hy ↦ ?_⟩
  choose tStar ht_le ht_lt hi_mem using fun n ↦ hlive.2 i (φ n)
  have htStar_top : Filter.Tendsto tStar Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono ht_le hφ_mono.tendsto_atTop
  have hdiff0 : Filter.Tendsto (fun n ↦ u (tStar n) - u (φ n)) Filter.atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hall : ∀ᶠ t in Filter.atTop, ∀ s ∈ Finset.range T, dist (u (t + s) - u t) 0 < ε :=
      (Filter.eventually_all_finset (Finset.range T)).mpr fun s _ ↦
        Metric.tendsto_nhds.mp (tendsto_brTrajectory_add_sub M sched hb₀ s) ε hε
    exact (hφ_mono.tendsto_atTop.eventually hall).mono fun n hn ↦ by
      simpa [Nat.add_sub_of_le (ht_le n)] using
        hn (tStar n - φ n) (Finset.mem_range.mpr (Nat.sub_lt_left_of_lt_add (ht_le n) (ht_lt n)))
  have hu_tStar : Filter.Tendsto (fun n ↦ u (tStar n)) Filter.atTop (nhds w) := by
    have hsum : Filter.Tendsto (fun n ↦ (u (tStar n) - u (φ n)) + u (φ n))
        Filter.atTop (nhds (0 + w)) := hdiff0.add hφ_tend
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ sub_add_cancel _ _
  have hbr_tend : Filter.Tendsto (fun n ↦ assocBestResponse M i (u (tStar n)))
      Filter.atTop (nhds (assocBestResponse M i w)) :=
    (continuousOn_assocBestResponse_effectiveBidProfileSet M i w hw_eff).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tStar
        (Filter.Eventually.of_forall fun n ↦
          brTrajectory_mem_effectiveBidProfileSet M sched hb₀ (tStar n)))
  have hstep0 : Filter.Tendsto (fun n ↦ assocBestResponse M i (u (tStar n)) - u (tStar n) i)
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr (fun n ↦ ?_)
      ((tendsto_pi_nhds.mp (tendsto_brTrajectory_succ_sub M sched hb₀) i).comp htStar_top)
    dsimp only [Function.comp_def, Pi.sub_apply, u]
    rw [brTrajectory_succ, ← (Finset.mem_singleton.mp (hi_mem n)).symm, brStep_apply_self]
  have hbr_eq : assocBestResponse M i w = w i := sub_eq_zero.mp (tendsto_nhds_unique
    (hbr_tend.sub (((continuous_apply i).tendsto w).comp hu_tStar)) hstep0)
  have hmax := ((isMaxOn_associatedUtility_iff_eq_assocBestResponse M
    (effectiveBidProfileSet_subset_nonneg_prePrice M i hw_eff)).mpr hbr_eq.symm).2
  simpa [Function.update_eq_self] using isMaxOn_iff.mp hmax y hy

/-- Convergence of sequential $T$-live best-response dynamics to market equilibrium bid profiles
in `Metric.infDist`. -/
theorem tendsto_infDist_brTrajectory (M : LinearFisherMarket B G) [DecidableEq B] {T : ℕ}
    {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t})) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Filter.Tendsto
      (fun t ↦ Metric.infDist (brTrajectory M sched b₀ t) {b | IsMarketEquilibriumBid M b})
      Filter.atTop (nhds 0) :=
  tendsto_of_compact_of_mapClusterPt_apply (isCompact_effectiveBidProfileSet M)
    (brTrajectory_mem_effectiveBidProfileSet M sched hb₀)
    (Metric.continuous_infDist_pt {b | IsMarketEquilibriumBid M b}).continuousOn
    fun _ _ hcl ↦ Metric.infDist_zero_of_mem
      (isMarketEquilibriumBid_of_mapClusterPt_brTrajectory M hlive hb₀ hcl)

/-- Point convergence of market prices along sequential $T$-live best-response dynamics to
`equilibriumPrice M`. -/
theorem tendsto_marketPrice_brTrajectory (M : LinearFisherMarket B G) [DecidableEq B] {T : ℕ}
    {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t})) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Filter.Tendsto (fun t ↦ marketPrice (brTrajectory M sched b₀ t)) Filter.atTop
      (nhds (equilibriumPrice M)) :=
  tendsto_of_compact_of_mapClusterPt_apply (isCompact_effectiveBidProfileSet M)
    (brTrajectory_mem_effectiveBidProfileSet M sched hb₀) continuous_marketPrice.continuousOn
    fun _ _ hcl ↦ (isMarketEquilibriumBid_of_mapClusterPt_brTrajectory M hlive hb₀
      hcl).marketPrice_eq_equilibriumPrice

/-- Positive-valuation specialization of `tendsto_infDist_brTrajectory` on `bidProfileSet M`. -/
theorem tendsto_infDist_brTrajectory_of_pos_val (M : LinearFisherMarket B G) [DecidableEq B]
    (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) :
    Filter.Tendsto
      (fun t ↦ Metric.infDist (brTrajectory M sched b₀ t) {b | IsMarketEquilibriumBid M b})
      Filter.atTop (nhds 0) :=
  tendsto_infDist_brTrajectory M hlive (mem_effectiveBidProfileSet_iff.mpr fun i ↦ by
    rw [effectiveBidSet_eq_bidSet_of_pos M hpos i]; exact mem_bidProfileSet_iff.mp hb₀ i)

/-- Positive-valuation specialization of `tendsto_marketPrice_brTrajectory` on `bidProfileSet M`.
-/
theorem tendsto_marketPrice_brTrajectory_of_pos_val (M : LinearFisherMarket B G) [DecidableEq B]
    (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) :
    Filter.Tendsto (fun t ↦ marketPrice (brTrajectory M sched b₀ t)) Filter.atTop
      (nhds (equilibriumPrice M)) :=
  tendsto_marketPrice_brTrajectory M hlive (mem_effectiveBidProfileSet_iff.mpr fun i ↦ by
    rw [effectiveBidSet_eq_bidSet_of_pos M hpos i]; exact mem_bidProfileSet_iff.mp hb₀ i)

end SequentialBestResponse

/-! ### 6. Single-Player PRD Convergence to Best Response -/

section SinglePlayerPRD

/-- Strict positive support `{j ∈ G | 0 < x j}` of a buyer's bid vector `x : G → ℝ`. -/
noncomputable def bidSupport {G : Type*} [Fintype G] (x : G → ℝ) : Finset G := by
  classical exact Finset.univ.filter fun j ↦ 0 < x j

theorem bidSupport_def {G : Type*} [Fintype G] (x : G → ℝ) [DecidablePred fun j ↦ 0 < x j] :
    bidSupport x = Finset.univ.filter fun j ↦ 0 < x j := by ext j; simp [bidSupport]

@[simp, grind =]
theorem mem_bidSupport_iff {G : Type*} [Fintype G] {x : G → ℝ} {j : G} :
    j ∈ bidSupport x ↔ 0 < x j := by classical simp [bidSupport]

private lemma continuous_update_player {B G : Type*} [DecidableEq B] (b₀ : B → G → ℝ) (i : B) :
    Continuous fun z : G → ℝ ↦ Function.update b₀ i z :=
  continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hki] using continuous_const

variable {B G : Type*} [Fintype B] [Fintype G]

@[simp]
theorem bidSupport_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) :
    bidSupport (assocBestResponse M i b) = assocBestResponseSupport M i b := by ext j; simp

private lemma update_mem_effectiveBidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B} {z : G → ℝ}
    (hz : z ∈ effectiveBidSet M i) : Function.update b₀ i z ∈ effectiveBidProfileSet M := by
  rw [mem_effectiveBidProfileSet_iff]; intro k; by_cases hki : k = i
  · subst hki; simpa using hz
  · rw [Function.update_of_ne hki]; exact mem_effectiveBidProfileSet_iff.mp hb₀ k

/-- `b i` is a fixed point of `prdPlayerBid M b i` iff every positively bid good achieves
bang-per-buck `buyerUtility M b i / M.budget i`. -/
theorem prdPlayerBid_eq_self_iff_bangPerBuck (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ effectiveBidProfileSet M) (i : B) :
    prdPlayerBid M b i = b i ↔
      ∀ j, 0 < b i j → M.val i j / marketPrice b j = buyerUtility M b i / M.budget i := by
  have hb_nn : ∀ k j, 0 ≤ b k j := fun k j ↦ (mem_effectiveBidProfileSet_iff.mp hb k).1 j
  have hu_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb i
  have hB_pos := M.budget_pos i
  rw [funext_iff]; refine ⟨fun hfp j hbij ↦ ?_, fun hbang j ↦ ?_⟩
  · have hj := hfp j
    have hp_pos : 0 < marketPrice b j :=
      hbij.trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))
    rw [prdPlayerBid_def, tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij h)] at hj
    have hmul := (div_eq_iff hu_pos.ne').mp hj
    rw [div_eq_div_iff hp_pos.ne' hB_pos.ne']
    have h1 : M.budget i * (M.val i j * (b i j / marketPrice b j)) * marketPrice b j =
        M.budget i * M.val i j * b i j := by field_simp [hp_pos.ne']
    exact mul_right_cancel₀ (b := b i j) hbij.ne'
      (by linarith [congrArg (· * marketPrice b j) hmul])
  · rcases (hb_nn i j).eq_or_lt with hbij0 | hbij
    · simp [prdPlayerBid_def, tradingPostAlloc_def, ← hbij0]
    · rw [prdPlayerBid_def, tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij h)]
      have hrew : M.val i j * (b i j / marketPrice b j) =
          (M.val i j / marketPrice b j) * b i j := by ring
      rw [hrew, hbang j hbij]; field_simp [hB_pos.ne', hu_pos.ne']

private lemma buyerUtility_div_budget_eq_subsetBangPerBuck_of_fp (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) {i : B}
    (hfp : prdPlayerBid M b i = b i) :
    buyerUtility M b i / M.budget i = subsetBangPerBuck M i b (bidSupport (b i)) := by
  have hb_nn : ∀ k j, 0 ≤ b k j := fun k j ↦ (mem_effectiveBidProfileSet_iff.mp hb k).1 j
  have hbi := mem_effectiveBidProfileSet_iff.mp hb i
  have hbang := (prdPlayerBid_eq_self_iff_bangPerBuck M hb i).mp hfp
  set s := bidSupport (b i)
  rw [subsetBangPerBuck_def, eq_div_iff (budget_add_sum_prePrice_pos M
    (effectiveBidProfileSet_subset_nonneg_prePrice M i hb) s).ne']
  have hsum_s : ∑ j ∈ s, b i j = M.budget i := by
    rw [← hbi.2.1]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_bidSupport_iff, not_lt] at hj; exact le_antisymm hj (hbi.1 j)
  nth_rw 2 [← hsum_s]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
  have hbij := mem_bidSupport_iff.mp hj
  have hp_pos : 0 < marketPrice b j :=
    hbij.trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))
  have heq := (div_eq_iff hp_pos.ne').mp (hbang j hbij)
  rw [← prePrice_add_bid i b j] at heq; rw [heq]; ring

private lemma buyerUtility_update_assocBestResponse_div_budget (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (i : B) :
    buyerUtility M (Function.update b i (assocBestResponse M i b)) i / M.budget i =
      bestResponseThreshold M i b := by
  have hθ := effectiveBidProfileSet_subset_nonneg_prePrice M i hb
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  have hu_eq : buyerUtility M (Function.update b i (assocBestResponse M i b)) i =
      bestResponseThreshold M i b * M.budget i := by
    rw [buyerUtility_def, bundleUtility_def, ← hbs.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tradingPostAlloc_def, Function.update_self, marketPrice_update]
    split_ifs with hbj
    · have hrew : M.val i j *
          (assocBestResponse M i b j / (prePrice i b j + assocBestResponse M i b j)) =
          (M.val i j / (prePrice i b j + assocBestResponse M i b j)) *
            assocBestResponse M i b j := by ring
      rw [hrew, assocBestResponse_bangPerBuck_eq M hθ hbj]
    · simp [le_antisymm (not_lt.mp hbj) (hbs.1 j)]
  rw [hu_eq, mul_div_cancel_right₀ _ (M.budget_pos i).ne']

/-- No fixed point `b i ≠ assocBestResponse M i b` of `prdPlayerBid M · i` has support
containing `assocBestResponseSupport M i b`. -/
theorem not_assocBestResponseSupport_subset_of_prdPlayerBid_eq (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) {i : B}
    (hfp : prdPlayerBid M b i = b i) (hne : b i ≠ assocBestResponse M i b) :
    ¬ (assocBestResponseSupport M i b ⊆ bidSupport (b i)) := by
  intro hsub
  have hbi := mem_effectiveBidProfileSet_iff.mp hb i
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  have hθ := effectiveBidProfileSet_subset_nonneg_prePrice M i hb
  have hbang := (prdPlayerBid_eq_self_iff_bangPerBuck M hb i).mp hfp
  have hcs_le : buyerUtility M b i / M.budget i ≤ bestResponseThreshold M i b :=
    buyerUtility_div_budget_eq_subsetBangPerBuck_of_fp M hb hfp ▸
      subsetBangPerBuck_le_bestResponseThreshold M hθ _
  have hge_on_star : ∀ j ∈ assocBestResponseSupport M i b,
      assocBestResponse M i b j ≤ b i j := fun j hj ↦ by
    have hbj_star := mem_assocBestResponseSupport_iff.mp hj
    have hbij := mem_bidSupport_iff.mp (hsub hj)
    have haj : 0 < M.val i j := lt_of_le_of_ne (M.val_nonneg i j)
      fun h0 ↦ hbj_star.ne' (hbs.2.2 j h0.symm)
    have hdiv_le : M.val i j / (prePrice i b j + b i j) ≤
        M.val i j / (prePrice i b j + assocBestResponse M i b j) := by
      have h1 : M.val i j / (prePrice i b j + b i j) = buyerUtility M b i / M.budget i := by
        simpa [prePrice_add_bid] using hbang j hbij
      rw [h1, assocBestResponse_bangPerBuck_eq M hθ hbj_star]; exact hcs_le
    linarith [(div_le_div_iff_of_pos_left haj (add_pos_of_nonneg_of_pos (hθ j) hbij)
      (add_pos_of_nonneg_of_pos (hθ j) hbj_star)).mp hdiv_le]
  have hsum_s_bud : ∑ j ∈ bidSupport (b i), b i j = M.budget i := by
    rw [← hbi.2.1]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_bidSupport_iff, not_lt] at hj; exact le_antisymm hj (hbi.1 j)
  have hsum_sub_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hbi.1 j
  have heq_on_star : ∀ j ∈ assocBestResponseSupport M i b, assocBestResponse M i b j = b i j :=
    (Finset.sum_eq_sum_iff_of_le hge_on_star).mp
      (by linarith [sum_assocBestResponse_on_support M i b, Finset.sum_le_sum hge_on_star])
  have hsupp_eq : assocBestResponseSupport M i b = bidSupport (b i) := by
    classical
    by_contra hne_supp
    obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub hne_supp)
    have hle_er := Finset.sum_le_sum_of_subset_of_nonneg (s := assocBestResponseSupport M i b)
      (t := (bidSupport (b i)).erase k)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hk_not (h ▸ hj), hsub hj⟩) fun j _ _ ↦ hbi.1 j
    linarith [sum_assocBestResponse_on_support M i b, Finset.sum_le_sum hge_on_star,
      Finset.add_sum_erase (bidSupport (b i)) (b i) hk_mem, mem_bidSupport_iff.mp hk_mem]
  refine hne (funext fun j ↦ ?_)
  by_cases hj : j ∈ assocBestResponseSupport M i b
  · exact (heq_on_star j hj).symm
  · have hj_not_b : j ∉ bidSupport (b i) := hsupp_eq ▸ hj
    rw [mem_assocBestResponseSupport_iff, not_lt] at hj
    rw [mem_bidSupport_iff, not_lt] at hj_not_b
    exact (le_antisymm hj_not_b (hbi.1 j)).trans (le_antisymm hj (hbs.1 j)).symm

/-- `assocBestResponse M i b` achieves strictly higher `buyerUtility` than any other fixed point
`b i` of `prdPlayerBid M b i`. -/
theorem buyerUtility_lt_assocBestResponse_of_prdPlayerBid_eq (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) {i : B}
    (hfp : prdPlayerBid M b i = b i) (hne : b i ≠ assocBestResponse M i b) :
    buyerUtility M b i < buyerUtility M (Function.update b i (assocBestResponse M i b)) i := by
  refine (div_lt_div_iff_of_pos_right (M.budget_pos i)).mp ?_
  rw [buyerUtility_div_budget_eq_subsetBangPerBuck_of_fp M hb hfp,
    buyerUtility_update_assocBestResponse_div_budget M hb i]
  exact subsetBangPerBuck_lt_of_not_subset M (effectiveBidProfileSet_subset_nonneg_prePrice M i hb)
    _ (not_assocBestResponseSupport_subset_of_prdPlayerBid_eq M hb hfp hne)

private lemma singlePlayer_prd_eq_update (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b₀ : B → G → ℝ) (t : ℕ) :
    prdTrajectory M (fun _ ↦ {i}) b₀ t =
      Function.update b₀ i (prdTrajectory M (fun _ ↦ {i}) b₀ t i) := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext k j; by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki, prdTrajectory_succ,
          prdStep_apply_notMem M (Finset.notMem_singleton.mpr hki),
          congrFun (congrFun ih k) j, Function.update_of_ne hki]

private lemma singlePlayer_prd_bid_pos (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) (t : ℕ) {j : G} (haj : 0 < M.val i j) :
    0 < prdTrajectory M (fun _ ↦ {i}) b₀ t i j := by
  induction t with
  | zero => exact hb₀_pos j haj
  | succ t ih =>
      exact (prdStep_pos_iff M {i} (prdTrajectory_mem_effectiveBidProfileSet M _ hb₀ t) i j).mpr ih

private noncomputable def singlePlayerPriceFloor (M : LinearFisherMarket B G) [DecidableEq B]
    (b₀ : B → G → ℝ) (i : B) (j : G) : ℝ :=
  if 0 < prePrice i b₀ j then prePrice i b₀ j else min (b₀ i j) (M.budget i * M.val i j)

private lemma singlePlayerPriceFloor_pos (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} {i : B} (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) {j : G}
    (haj : 0 < M.val i j) : 0 < singlePlayerPriceFloor M b₀ i j := by
  dsimp [singlePlayerPriceFloor]; split_ifs with hpre
  · exact hpre
  · exact lt_min (hb₀_pos j haj) (mul_pos (M.budget_pos i) haj)

private lemma singlePlayerPriceFloor_le_traj (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) (t : ℕ) {j : G} (haj : 0 < M.val i j) :
    singlePlayerPriceFloor M b₀ i j ≤
      prePrice i b₀ j + prdTrajectory M (fun _ ↦ {i}) b₀ t i j := by
  have hθ0 := effectiveBidProfileSet_subset_nonneg_prePrice M i hb₀ j
  have hbt_nn := (mem_effectiveBidProfileSet_iff.mp
    (prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t) i).1 j
  dsimp [singlePlayerPriceFloor]; split_ifs with hpre
  · linarith
  · have hpre0 : prePrice i b₀ j = 0 := le_antisymm (not_lt.mp hpre) hθ0
    rw [hpre0, zero_add]; rcases t with _ | s
    · exact min_le_left _ _
    · have hbs_eff := prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ s
      have hbs_pos : 0 < prdTrajectory M (fun _ ↦ {i}) b₀ s i j :=
        singlePlayer_prd_bid_pos M hb₀ hb₀_pos s haj
      have hp_eq : marketPrice (prdTrajectory M (fun _ ↦ {i}) b₀ s) j =
          prdTrajectory M (fun _ ↦ {i}) b₀ s i j := by
        conv_lhs => rw [singlePlayer_prd_eq_update M i b₀ s, marketPrice_update]
        rw [hpre0, zero_add]
      have halloc_one : tradingPostAlloc (prdTrajectory M (fun _ ↦ {i}) b₀ s) i j = 1 := by
        rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbs_pos h), hp_eq,
          div_self hbs_pos.ne']
      have hu_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hbs_eff i
      have hu_le := buyerUtility_le_one M
        (fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hbs_eff k).1 l) i
      rw [prdTrajectory_succ, prdStep_apply_mem M (Finset.mem_singleton_self i)]
      refine (min_le_right _ _).trans ?_
      rw [prdPlayerBid_def, halloc_one, mul_one, le_div_iff₀ hu_pos]
      exact mul_le_of_le_one_right (mul_nonneg (M.budget_pos i).le (M.val_nonneg i j)) hu_le

private def singlePlayerInvSet (M : LinearFisherMarket B G) [DecidableEq B] (b₀ : B → G → ℝ)
    (i : B) : Set (G → ℝ) :=
  effectiveBidSet M i ∩
    {z | ∀ j, 0 < M.val i j → singlePlayerPriceFloor M b₀ i j ≤ prePrice i b₀ j + z j}

private lemma isCompact_singlePlayerInvSet (M : LinearFisherMarket B G) [DecidableEq B]
    (b₀ : B → G → ℝ) (i : B) : IsCompact (singlePlayerInvSet M b₀ i) := by
  refine (isCompact_effectiveBidSet M i).inter_right ?_
  have heq : {z : G → ℝ | ∀ j, 0 < M.val i j →
      singlePlayerPriceFloor M b₀ i j ≤ prePrice i b₀ j + z j} =
      ⋂ (j : G) (_ : 0 < M.val i j),
        {z : G → ℝ | singlePlayerPriceFloor M b₀ i j ≤ prePrice i b₀ j + z j} := by ext z; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.add (continuous_apply j))

private lemma continuousOn_val_mul_alloc_singlePlayerInvSet (M : LinearFisherMarket B G)
    [DecidableEq B] {b₀ : B → G → ℝ} {i : B} (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j)
    (j : G) :
    ContinuousOn (fun z ↦ M.val i j * tradingPostAlloc (Function.update b₀ i z) i j)
      (singlePlayerInvSet M b₀ i) := by
  by_cases haj : 0 < M.val i j
  · refine ((continuousOn_const (c := M.val i j)).mul ((continuous_apply j).continuousOn.div
      (continuousOn_const.add (continuous_apply j).continuousOn)
      fun z (hz : z ∈ singlePlayerInvSet M b₀ i) ↦
        ((singlePlayerPriceFloor_pos M hb₀_pos haj).trans_le (hz.2 j haj)).ne')).congr
      fun z hz ↦ ?_
    rw [tradingPostAlloc_def, Function.update_self, marketPrice_update]
    split_ifs with hzj
    · rfl
    · simp [le_antisymm (not_lt.mp hzj) ((mem_effectiveBidSet_iff.mp hz.1).1 j)]
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun z _ ↦ ?_
    rw [le_antisymm (not_lt.mp haj) (M.val_nonneg i j), zero_mul]

private lemma continuousOn_buyerUtility_singlePlayerInvSet (M : LinearFisherMarket B G)
    [DecidableEq B] {b₀ : B → G → ℝ} {i : B} (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) :
    ContinuousOn (fun z ↦ buyerUtility M (Function.update b₀ i z) i)
      (singlePlayerInvSet M b₀ i) := by
  simp_rw [buyerUtility_def, bundleUtility_def]
  have := continuousOn_val_mul_alloc_singlePlayerInvSet M hb₀_pos; fun_prop

private lemma continuousOn_prdPlayerBid_singlePlayerInvSet (M : LinearFisherMarket B G)
    [DecidableEq B] {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) :
    ContinuousOn (fun z ↦ prdPlayerBid M (Function.update b₀ i z) i)
      (singlePlayerInvSet M b₀ i) :=
  continuousOn_pi.mpr fun j ↦ (continuousOn_const.mul
    (continuousOn_val_mul_alloc_singlePlayerInvSet M hb₀_pos j)).div
    (continuousOn_buyerUtility_singlePlayerInvSet M hb₀_pos)
    fun _ (hz : _ ∈ singlePlayerInvSet M b₀ i) ↦
      (buyerUtility_pos_of_mem_effectiveBidProfileSet M
        (update_mem_effectiveBidProfileSet M hb₀ hz.1) i).ne'

private lemma finite_setOf_prdPlayerBid_fixedPoint (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) (i : B) :
    {z ∈ effectiveBidSet M i | prdPlayerBid M (Function.update b₀ i z) i = z}.Finite := by
  classical
  let fpFormula : Finset G → G → ℝ := fun s j ↦
    if j ∈ s then M.val i j / subsetBangPerBuck M i b₀ s - prePrice i b₀ j else 0
  refine (Set.finite_range fpFormula).subset
    fun z ⟨hz_eff, hfp⟩ ↦ ⟨bidSupport z, funext fun j ↦ ?_⟩
  dsimp [fpFormula]
  have hupd_eff := update_mem_effectiveBidProfileSet M hb₀ hz_eff
  have hfp' : prdPlayerBid M (Function.update b₀ i z) i = Function.update b₀ i z i := by
    simpa using hfp
  have hcs := buyerUtility_div_budget_eq_subsetBangPerBuck_of_fp M hupd_eff hfp'
  simp only [Function.update_self, subsetBangPerBuck_update_self] at hcs
  have hcs_pos : 0 < subsetBangPerBuck M i b₀ (bidSupport z) :=
    hcs ▸ div_pos (buyerUtility_pos_of_mem_effectiveBidProfileSet M hupd_eff i) (M.budget_pos i)
  split_ifs with hj
  · have hzj_pos := mem_bidSupport_iff.mp hj
    have hbang := (prdPlayerBid_eq_self_iff_bangPerBuck M hupd_eff i).mp hfp' j
      (by simpa using hzj_pos)
    rw [marketPrice_update, hcs] at hbang
    have hmul := (div_eq_iff (add_pos_of_nonneg_of_pos
      (effectiveBidProfileSet_subset_nonneg_prePrice M i hb₀ j) hzj_pos).ne').mp hbang
    field_simp [hcs_pos.ne']; linarith
  · rw [mem_bidSupport_iff, not_lt] at hj
    exact (le_antisymm hj ((mem_effectiveBidSet_iff.mp hz_eff).1 j)).symm

private lemma exists_tendsto_of_compact_step_zero_finite_cluster {X : Type*} [MetricSpace X]
    {K S : Set X} (hK : IsCompact K) (hS : S.Finite) {x : ℕ → X} (hx : ∀ t, x t ∈ K)
    (hstep : Filter.Tendsto (fun t ↦ dist (x (t + 1)) (x t)) Filter.atTop (nhds 0))
    (hcl_sub : ∀ w, MapClusterPt w Filter.atTop x → w ∈ S) :
    ∃ w ∈ K ∩ S, Filter.Tendsto x Filter.atTop (nhds w) := by
  obtain ⟨w₀, hw₀_K, hw₀_cl⟩ := hK.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hx))
  refine ⟨w₀, ⟨hw₀_K, hcl_sub w₀ hw₀_cl⟩,
    hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hx)
      fun w₁ _ hw₁_cl ↦ ?_⟩
  by_contra hne
  have hS'_fin : (S \ {w₀}).Finite := hS.sdiff
  obtain ⟨d, hd_pos, hd_le⟩ : ∃ d > 0, ∀ z ∈ S \ {w₀}, d ≤ dist w₀ z := by
    classical
    let fs := hS'_fin.toFinset
    have himg_ne : (fs.image (dist w₀)).Nonempty :=
      ((Set.Finite.toFinset_nonempty hS'_fin).mpr ⟨w₁, hcl_sub w₁ hw₁_cl, hne⟩).image _
    refine ⟨(fs.image (dist w₀)).min' himg_ne, ?_, fun z hz ↦ Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨z, (hS'_fin.mem_toFinset).mpr hz, rfl⟩)⟩
    obtain ⟨z, hz_fs, hz_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
    exact hz_eq ▸ dist_pos.mpr (Ne.symm ((hS'_fin.mem_toFinset).mp hz_fs).2)
  set r : ℝ := d / 3
  have hr_pos : 0 < r := by positivity
  let A : Set X := {y ∈ K | r ≤ dist w₀ y ∧ dist w₀ y ≤ 2 * r}
  have hA_comp : IsCompact A := hK.of_isClosed_subset
    (hK.isClosed.inter ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
      (isClosed_le (continuous_const.dist continuous_id) continuous_const))) fun _ hy ↦ hy.1
  have hev_not_A : ∀ᶠ t in Filter.atTop, x t ∉ A := by
    rw [← Filter.not_frequently]; intro hfreqA
    obtain ⟨ψ, hψ_mono, hψ_A⟩ := Filter.extraction_of_frequently_atTop hfreqA
    obtain ⟨z, hzA, ms, hms_mono, hz_conv⟩ := hA_comp.tendsto_subseq hψ_A
    have hz_cl : MapClusterPt z Filter.atTop x :=
      ((mapClusterPt_comp (u := x) (φ := fun n ↦ ψ (ms n))).mp hz_conv.mapClusterPt).mono
        (hψ_mono.comp hms_mono).tendsto_atTop
    by_cases hzw : z = w₀
    · subst hzw; have := hzA.2.1; rw [dist_self] at this; linarith
    · have := hd_le z ⟨hcl_sub z hz_cl, hzw⟩; have := hzA.2.2; dsimp [r] at *; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hev_not_A.and (hstep.eventually (gt_mem_nhds hr_pos)))
  obtain ⟨t₀, ht₀_ge, ht₀_ball⟩ := Filter.frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hw₀_cl (Metric.ball w₀ r) (Metric.ball_mem_nhds w₀ hr_pos)) N
  have hstay : ∀ k, dist w₀ (x (t₀ + k)) < r := fun k ↦ by
    induction k with
    | zero => simpa [dist_comm] using Metric.mem_ball.mp ht₀_ball
    | succ k ih =>
        have hst : dist (x (t₀ + (k + 1))) (x (t₀ + k)) < r := by
          simpa [Nat.add_assoc] using (hN (t₀ + k) (le_trans ht₀_ge (Nat.le_add_right _ _))).2
        by_contra hge_r
        exact (hN (t₀ + (k + 1)) (le_trans ht₀_ge (Nat.le_add_right _ _))).1
          ⟨hx _, not_lt.mp hge_r, by
            linarith [dist_triangle w₀ (x (t₀ + k)) (x (t₀ + (k + 1))),
              dist_comm (x (t₀ + k)) (x (t₀ + (k + 1)))]⟩
  obtain ⟨t₁, ht₁_ge, ht₁_ball⟩ := Filter.frequently_atTop.mp
    (mapClusterPt_iff_frequently.mp hw₁_cl (Metric.ball w₁ r) (Metric.ball_mem_nhds w₁ hr_pos)) t₀
  have hlt_t₁ : dist w₀ (x t₁) < r := by simpa [Nat.add_sub_of_le ht₁_ge] using hstay (t₁ - t₀)
  have htri : dist w₀ w₁ < 2 * r := by
    linarith [dist_triangle w₀ (x t₁) w₁, Metric.mem_ball.mp ht₁_ball]
  have := hd_le w₁ ⟨hcl_sub w₁ hw₁_cl, hne⟩; dsimp [r] at htri; linarith

private lemma exists_tendsto_singlePlayer_prd_fixedPoint (M : LinearFisherMarket B G)
    [DecidableEq B] {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) :
    ∃ w ∈ singlePlayerInvSet M b₀ i,
      prdPlayerBid M (Function.update b₀ i w) i = w ∧
      Filter.Tendsto (fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i) Filter.atTop (nhds w) := by
  let K := singlePlayerInvSet M b₀ i
  have hK_comp := isCompact_singlePlayerInvSet M b₀ i
  let u := fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i
  have hu_mem : ∀ t, u t ∈ K := fun t ↦
    ⟨mem_effectiveBidProfileSet_iff.mp
        (prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t) i,
      fun _ haj ↦ singlePlayerPriceFloor_le_traj M hb₀ hb₀_pos t haj⟩
  let F : (G → ℝ) → (G → ℝ) := fun z ↦ prdPlayerBid M (Function.update b₀ i z) i
  have hF_cont : ContinuousOn F K := continuousOn_prdPlayerBid_singlePlayerInvSet M hb₀ hb₀_pos
  have hu_succ : ∀ t, u (t + 1) = F (u t) := fun t ↦ by
    dsimp only [u, F]
    rw [prdTrajectory_succ, prdStep_apply_mem M (Finset.mem_singleton_self i),
      ← singlePlayer_prd_eq_update M i b₀ t]
  let V : (G → ℝ) → ℝ := fun z ↦ associatedUtility M (Function.update b₀ i z) i
  have hV_cont : Continuous V :=
    (continuous_associatedUtility M i).comp (continuous_update_player b₀ i)
  have hV_eq : ∀ t, V (u t) = associatedUtility M (prdTrajectory M (fun _ ↦ {i}) b₀ t) i :=
    fun t ↦ by dsimp only [V, u]; rw [← singlePlayer_prd_eq_update M i b₀ t]
  have hV_mono : Monotone (fun t ↦ V (u t)) := monotone_nat_of_le_succ fun t ↦ by
    rw [hV_eq, hV_eq, prdTrajectory_succ]
    linarith [associatedUtility_prdStep_singleton_sub M i (prdTrajectory M (fun _ ↦ {i}) b₀ t),
      potentialPhi_le_prdStep M {i}
        (prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t)]
  have hV_conv := tendsto_atTop_ciSup hV_mono
    ⟨associatedUtility M b₀ i + (potentialPhiMax M - potentialPhi M b₀),
      Set.forall_mem_range.mpr fun t ↦ by
        rw [hV_eq t, singlePlayer_prd_eq_update M i b₀ t]
        linarith [associatedUtility_update_sub M b₀ i (u t), potentialPhi_le_potentialPhiMax M
          (singlePlayer_prd_eq_update M i b₀ t ▸
            prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t)]⟩
  have hcl_fp : ∀ w, MapClusterPt w Filter.atTop u → w ∈ K ∧ F w = w := fun w hw_cl ↦ by
    have hw_K : w ∈ K := mapClusterPt_mem_of_isClosed hK_comp.isClosed hu_mem hw_cl
    refine ⟨hw_K, ?_⟩
    have hVw := eq_of_mapClusterPt_of_tendsto_comp hu_mem hw_K hw_cl hV_cont.continuousOn hV_conv
    have hVF_conv : Filter.Tendsto (fun t ↦ V (F (u t))) Filter.atTop (nhds (⨆ t, V (u t))) :=
      Filter.Tendsto.congr (fun t ↦ by dsimp only [Function.comp_def]; rw [hu_succ])
        (hV_conv.comp (Filter.tendsto_add_atTop_nat 1))
    have hVFw := eq_of_mapClusterPt_of_tendsto_comp hu_mem hw_K hw_cl
      (hV_cont.comp_continuousOn hF_cont) hVF_conv
    have hstep_eq : prdStep M {i} (Function.update b₀ i w) = Function.update b₀ i (F w) := by
      ext k j; by_cases hki : k = i
      · subst hki; simp [F, prdStep_apply_mem M (Finset.mem_singleton_self k)]
      · rw [prdStep_apply_notMem M (Finset.notMem_singleton.mpr hki), Function.update_of_ne hki,
          Function.update_of_ne hki]
    by_contra hne
    have hlt := associatedUtility_lt_prdStep_singleton M (i := i)
      (update_mem_effectiveBidProfileSet M hb₀ hw_K.1)
      fun heq ↦ hne (by simpa [hstep_eq] using congrFun heq i)
    rw [hstep_eq] at hlt; change V w < V (F w) at hlt; dsimp only [Function.comp_def] at hVFw
    linarith
  have hstep_zero : Filter.Tendsto (fun t ↦ dist (u (t + 1)) (u t)) Filter.atTop (nhds 0) := by
    have hsub0 := tendsto_of_compact_of_mapClusterPt_apply hK_comp hu_mem
      (hF_cont.sub continuousOn_id) fun w _ hw_cl ↦ by
        change F w - w = 0; rw [(hcl_fp w hw_cl).2, sub_self]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hsub0 ε hε).mono fun t ht ↦ ?_
    dsimp only [Pi.sub_apply, id_eq] at ht
    rw [dist_zero_right, ← dist_eq_norm, ← hu_succ t] at ht
    rwa [Real.dist_eq, sub_zero, abs_dist]
  obtain ⟨w, ⟨hw_K, hw_S⟩, hw_tend⟩ := exists_tendsto_of_compact_step_zero_finite_cluster hK_comp
    (finite_setOf_prdPlayerBid_fixedPoint M hb₀ i) hu_mem hstep_zero
    fun w hw_cl ↦ ⟨(hcl_fp w hw_cl).1.1, (hcl_fp w hw_cl).2⟩
  exact ⟨w, hw_K, hw_S.2, hw_tend⟩

/-- No fixed point `w ≠ assocBestResponse M i b₀` of `prdPlayerBid M · i` is a cluster point of
player `i`'s single-player PRD bid sequence. -/
theorem not_mapClusterPt_of_prdPlayerBid_eq_ne (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) {w : G → ℝ} (hw : w ∈ effectiveBidSet M i)
    (hfp : prdPlayerBid M (Function.update b₀ i w) i = w) (hne : w ≠ assocBestResponse M i b₀) :
    ¬ MapClusterPt w Filter.atTop (fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i) := by
  intro hcl
  let u := fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i
  have hu_mem : ∀ t, u t ∈ singlePlayerInvSet M b₀ i := fun t ↦
    ⟨mem_effectiveBidProfileSet_iff.mp
        (prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t) i,
      fun _ haj ↦ singlePlayerPriceFloor_le_traj M hb₀ hb₀_pos t haj⟩
  obtain ⟨w₀, _, _, htend₀⟩ := exists_tendsto_singlePlayer_prd_fixedPoint M hb₀ hb₀_pos
  have htend : Filter.Tendsto u Filter.atTop (nhds w) :=
    eq_of_nhds_neBot (ClusterPt.mono hcl htend₀).neBot ▸ htend₀
  have hw_K : w ∈ singlePlayerInvSet M b₀ i :=
    ⟨hw, (mapClusterPt_mem_of_isClosed (isCompact_singlePlayerInvSet M b₀ i).isClosed
      hu_mem hcl).2⟩
  have hbw_eff := update_mem_effectiveBidProfileSet M hb₀ hw
  have hfp' : prdPlayerBid M (Function.update b₀ i w) i = Function.update b₀ i w i := by
    simpa using hfp
  have hne' : Function.update b₀ i w i ≠ assocBestResponse M i (Function.update b₀ i w) := by
    simpa [assocBestResponse_update_self] using hne
  have hnot_sub := not_assocBestResponseSupport_subset_of_prdPlayerBid_eq M hbw_eff hfp' hne'
  simp only [assocBestResponseSupport_update_self, Function.update_self] at hnot_sub
  obtain ⟨j₀, hj₀_star, hj₀_not_w⟩ := Finset.not_subset.mp hnot_sub
  have hbj₀_star := mem_assocBestResponseSupport_iff.mp hj₀_star
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b₀)
  have haj₀ : 0 < M.val i j₀ := lt_of_le_of_ne (M.val_nonneg i j₀)
    fun h0 ↦ hbj₀_star.ne' (hbs.2.2 j₀ h0.symm)
  have hwj₀0 : w j₀ = 0 := le_antisymm
    (not_lt.mp (mem_bidSupport_iff.not.mp hj₀_not_w)) ((mem_effectiveBidSet_iff.mp hw).1 j₀)
  have hθ := effectiveBidProfileSet_subset_nonneg_prePrice M i hb₀
  have hpre_pos : 0 < prePrice i b₀ j₀ := by
    have hfl := hw_K.2 j₀ haj₀; rw [hwj₀0, add_zero] at hfl
    exact (singlePlayerPriceFloor_pos M hb₀_pos haj₀).trans_le hfl
  have hu_lt := buyerUtility_lt_assocBestResponse_of_prdPlayerBid_eq M hbw_eff hfp' hne'
  simp only [assocBestResponse_update_self, Function.update_idem] at hu_lt
  have hbang_gt : buyerUtility M (Function.update b₀ i w) i / M.budget i <
      M.val i j₀ / (prePrice i b₀ j₀ + w j₀) :=
    (buyerUtility_update_assocBestResponse_div_budget M hb₀ i ▸
      (div_lt_div_iff_of_pos_right (M.budget_pos i)).mpr hu_lt).trans
      (assocBestResponse_bangPerBuck_eq M hθ hbj₀_star ▸ hwj₀0.symm ▸
        (add_zero (prePrice i b₀ j₀)).symm ▸ div_lt_div_of_pos_left haj₀ hpre_pos (by linarith))
  let gap : (G → ℝ) → ℝ := fun z ↦ M.val i j₀ / (prePrice i b₀ j₀ + z j₀) -
    buyerUtility M (Function.update b₀ i z) i / M.budget i
  have hgap_cont : ContinuousOn gap (singlePlayerInvSet M b₀ i) :=
    (continuousOn_const.div (continuousOn_const.add (continuous_apply j₀).continuousOn)
      fun z (hz : z ∈ singlePlayerInvSet M b₀ i) ↦
        ((singlePlayerPriceFloor_pos M hb₀_pos haj₀).trans_le (hz.2 j₀ haj₀)).ne').sub
      ((continuousOn_buyerUtility_singlePlayerInvSet M hb₀_pos).div_const _)
  have hgap_tend : Filter.Tendsto (fun t ↦ gap (u t)) Filter.atTop (nhds (gap w)) :=
    (hgap_cont w hw_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
        (Filter.Eventually.of_forall hu_mem))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hgap_tend.eventually (lt_mem_nhds (sub_pos.mpr hbang_gt)))
  have hinc : ∀ t ≥ T, u t j₀ < u (t + 1) j₀ := fun t ht ↦ by
    have hgt := sub_pos.mp (hT t ht)
    have hut_pos : 0 < u t j₀ := singlePlayer_prd_bid_pos M hb₀ hb₀_pos t haj₀
    have hu_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M
      (prdTrajectory_mem_effectiveBidProfileSet M (fun _ ↦ {i}) hb₀ t) i
    have hstep_j₀ : u (t + 1) j₀ =
        ((M.val i j₀ / (prePrice i b₀ j₀ + u t j₀)) /
          (buyerUtility M (Function.update b₀ i (u t)) i / M.budget i)) * u t j₀ := by
      have hp_t : marketPrice (prdTrajectory M (fun _ ↦ {i}) b₀ t) j₀ =
          prePrice i b₀ j₀ + prdTrajectory M (fun _ ↦ {i}) b₀ t i j₀ := by
        conv_lhs => rw [singlePlayer_prd_eq_update M i b₀ t, marketPrice_update]
      dsimp only [u]
      rw [prdTrajectory_succ, prdStep_apply_mem M (Finset.mem_singleton_self i), prdPlayerBid_def,
        tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hut_pos h), hp_t,
        ← singlePlayer_prd_eq_update M i b₀ t]
      have := (add_pos_of_nonneg_of_pos (hθ j₀) hut_pos).ne'
      have := (M.budget_pos i).ne'; have := hu_pos.ne'; field_simp
    have hden_pos : 0 < buyerUtility M (Function.update b₀ i (u t)) i / M.budget i := by
      rw [← singlePlayer_prd_eq_update M i b₀ t]; exact div_pos hu_pos (M.budget_pos i)
    rw [hstep_j₀]; exact lt_mul_of_one_lt_left hut_pos ((one_lt_div hden_pos).mpr hgt)
  have hge_T : ∀ k, u T j₀ ≤ u (T + k) j₀ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hinc (T + k) (Nat.le_add_right _ _)).le
  have hj₀_tend : Filter.Tendsto (fun k ↦ u (T + k) j₀) Filter.atTop (nhds 0) := by
    have hc := hwj₀0 ▸ tendsto_pi_nhds.mp htend j₀
    simpa [Function.comp_def, Nat.add_comm] using hc.comp (Filter.tendsto_add_atTop_nat T)
  linarith [ge_of_tendsto hj₀_tend (Filter.Eventually.of_forall hge_T),
    singlePlayer_prd_bid_pos M hb₀ hb₀_pos T haj₀]

/-- When player `i` starts with positive bids on all positively valued goods and all other players'
bids in `b₀ ∈ effectiveBidProfileSet M` are held fixed, player `i`'s repeated proportional response
bids converge to `assocBestResponse M i b₀`. -/
theorem tendsto_singlePlayer_prd_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B]
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) {i : B}
    (hb₀_pos : ∀ j, 0 < M.val i j → 0 < b₀ i j) :
    Filter.Tendsto (fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i) Filter.atTop
      (nhds (assocBestResponse M i b₀)) := by
  obtain ⟨w, hw_K, hfp, htend⟩ := exists_tendsto_singlePlayer_prd_fixedPoint M hb₀ hb₀_pos
  have heq : w = assocBestResponse M i b₀ := by
    by_contra hne
    exact not_mapClusterPt_of_prdPlayerBid_eq_ne M hb₀ hb₀_pos hw_K.1 hfp hne
      (ClusterPt.of_le_nhds htend)
  rwa [← heq]

/-- Specialization of `tendsto_singlePlayer_prd_assocBestResponse` to `b₀ ∈ bidProfileSet M` when
all valuations of player `i` are strictly positive (`∀ j, 0 < M.val i j`). -/
theorem tendsto_singlePlayer_prd_assocBestResponse_of_pos_val (M : LinearFisherMarket B G)
    [DecidableEq B] {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) {i : B}
    (hval : ∀ j, 0 < M.val i j) (hb₀_pos : ∀ j, 0 < b₀ i j) :
    Filter.Tendsto (fun t ↦ prdTrajectory M (fun _ ↦ {i}) b₀ t i) Filter.atTop
      (nhds (assocBestResponse M i b₀)) := by
  let M' : LinearFisherMarket B G := ⟨M.budget, fun _ ↦ M.val i, M.budget_pos,
    fun _ ↦ M.val_nonneg i, fun _ ↦ M.val_sum_eq_one i, fun j ↦ ⟨i, hval j⟩⟩
  have hb₀_eff' : b₀ ∈ effectiveBidProfileSet M' := mem_effectiveBidProfileSet_iff.mpr fun k ↦ by
    rw [effectiveBidSet_eq_bidSet_of_pos M' (fun _ j ↦ hval j) k]
    exact mem_bidProfileSet_iff.mp hb₀ k
  have htraj_eq : ∀ t, prdTrajectory M' (fun _ ↦ {i}) b₀ t =
      prdTrajectory M (fun _ ↦ {i}) b₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
        ext k j; rw [prdTrajectory_succ, prdTrajectory_succ, ih]; by_cases hki : k = i
        · subst hki; simp [prdStep_apply_mem _ (Finset.mem_singleton_self k), prdPlayerBid_def,
            buyerUtility_def, bundleUtility_def, M']
        · rw [prdStep_apply_notMem _ (Finset.notMem_singleton.mpr hki),
            prdStep_apply_notMem _ (Finset.notMem_singleton.mpr hki)]
  have hθ := bidProfileSet_subset_nonneg_prePrice M i hb₀
  have hbr_eq : assocBestResponse M' i b₀ = assocBestResponse M i b₀ :=
    (isMaxOn_associatedUtility_iff_eq_assocBestResponse M hθ).mp
      ⟨assocBestResponse_mem_effectiveBidSet M' i b₀, isMaxOn_assocBestResponse M' hθ⟩
  simpa only [htraj_eq, hbr_eq] using
    tendsto_singlePlayer_prd_assocBestResponse M' hb₀_eff' fun j _ ↦ hb₀_pos j

end SinglePlayerPRD

end Papers.arxiv_2307_04108
