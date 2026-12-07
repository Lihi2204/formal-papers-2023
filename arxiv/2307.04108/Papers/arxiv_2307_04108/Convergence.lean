module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v2), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04108.EquilibriumPotential
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of Asynchronous Proportional Response Dynamics

This module formalizes Section 1, Section 6, and Appendix D (`\label{lemma:dist_from_eq}`, and
supporting stability, continuity, and condensation-point
exclusion lemmas) of Kolumbus, Levy, and Nisan (`arXiv:2307.04108v2`) under standard Lean axioms.

## Source correspondence

- `\label{sec:convergence}`, Appendix D price floor & continuity: `goodMinBudgetVal`,
  `prdPriceFloor`, `posPriceBidSet`, `flooredBidSet`, `prdPriceFloor_pos`,
  `prdPriceFloor_le_marketPrice_prdStep`, `prdPriceFloor_le_marketPrice_prdTrajectory`,
  `continuousOn_buyerUtility_posPrice`, `continuousOn_prdStep_posPrice`.
- `\label{lemma:dist_from_eq}`: `toEuclideanProfile`, `infDist_lt_of_potentialPhi_gt`,
  `euclidean_infDist_lt_of_potentialPhi_gt`.
- Appendix D `stableSet` & composition: `potentialPhi_lt_prdStep_of_sdiff_stableSet_nonempty`,
  `exists_delta_potentialPhi_lt_prdStep`, `exists_eps_potentialPhi_lt_prdStep_comp`.
- Appendix D condensation-point exclusion, `\label{thm:convergence}`:
  `stableSet_eq_univ_of_mapClusterPt_prdTrajectory`, `tendsto_dist_succ_prdTrajectory`,
  `marketPrice_and_buyerUtility_eq_of_same_support`,
  `tendsto_price_and_buyerUtility_of_mapClusterPt`,
  `isMarketEquilibriumBid_of_mapClusterPt_prdTrajectory`, `tendsto_potentialPhi_prdTrajectory`,
  `tendsto_infDist_prdTrajectory`, `tendsto_euclidean_infDist_prdTrajectory`,
  `tendsto_marketPrice_prdTrajectory`, `tendsto_infDist_prdTrajectory_of_pos_val`,
  `tendsto_euclidean_infDist_prdTrajectory_of_pos_val`,
  `tendsto_marketPrice_prdTrajectory_of_pos_val`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset Filter
open scoped Topology

/-! ### 1. Uniform Positive Price Floor and Continuity of Subset PRD Updates -/

section PriceFloorAndContinuity

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Minimum positive budget-valuation product `min_{i : a_{ij} > 0} B_i * a_{ij}` for good `j`. -/
noncomputable def goodMinBudgetVal (M : LinearFisherMarket B G) (j : G) : ℝ :=
  sInf ((fun i : B ↦ M.budget i * M.val i j) '' {i : B | 0 < M.val i j})

theorem goodMinBudgetVal_def (M : LinearFisherMarket B G) (j : G) :
    goodMinBudgetVal M j =
      sInf ((fun i : B ↦ M.budget i * M.val i j) '' {i : B | 0 < M.val i j}) := by rfl

/-- Strict positivity of `goodMinBudgetVal M j` for every good `j`. -/
theorem goodMinBudgetVal_pos (M : LinearFisherMarket B G) (j : G) :
    0 < goodMinBudgetVal M j := by
  let S : Set ℝ := (fun i : B ↦ M.budget i * M.val i j) '' {i : B | 0 < M.val i j}
  obtain ⟨i₀, hi₀⟩ := M.good_desired j
  obtain ⟨i, hi, heq⟩ := S.toFinite.isCompact.sInf_mem ⟨M.budget i₀ * M.val i₀ j, i₀, hi₀, rfl⟩
  rw [goodMinBudgetVal_def, ← heq]; exact mul_pos (M.budget_pos i) hi

/-- Pointwise lower bound `goodMinBudgetVal M j ≤ M.budget i * M.val i j` when `0 < M.val i j`. -/
theorem goodMinBudgetVal_le (M : LinearFisherMarket B G) {i : B} {j : G} (hval : 0 < M.val i j) :
    goodMinBudgetVal M j ≤ M.budget i * M.val i j :=
  csInf_le (((fun k : B ↦ M.budget k * M.val k j) '' {k : B | 0 < M.val k j}).toFinite.bddBelow)
    ⟨i, hval, rfl⟩

/-- Uniform trajectory price floor `min (marketPrice b₀ j) (goodMinBudgetVal M j)`. -/
noncomputable def prdPriceFloor (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) (j : G) : ℝ :=
  min (marketPrice b₀ j) (goodMinBudgetVal M j)

theorem prdPriceFloor_def (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) :
    prdPriceFloor M b₀ = fun j ↦ min (marketPrice b₀ j) (goodMinBudgetVal M j) := by rfl

@[simp] theorem prdPriceFloor_apply (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) (j : G) :
    prdPriceFloor M b₀ j = min (marketPrice b₀ j) (goodMinBudgetVal M j) := by rfl

/-- Positive bids on all positively valued buyer-good pairs yield strictly positive prices. -/
theorem marketPrice_pos_of_pos_on_pos_val (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb_nn : ∀ i j, 0 ≤ b i j) (hb_pos : ∀ i j, 0 < M.val i j → 0 < b i j) (j : G) :
    0 < marketPrice b j := by
  obtain ⟨i, hi⟩ := M.good_desired j
  exact (hb_pos i j hi).trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))

/-- Strict positivity of `prdPriceFloor M b₀ j` whenever all goods have positive initial price. -/
theorem prdPriceFloor_pos (M : LinearFisherMarket B G) {b₀ : B → G → ℝ}
    (hp₀ : ∀ j, 0 < marketPrice b₀ j) (j : G) : 0 < prdPriceFloor M b₀ j :=
  lt_min (hp₀ j) (goodMinBudgetVal_pos M j)

/-- Strict positivity of `prdPriceFloor M b₀ j` for interior-supported nonnegative `b₀`. -/
theorem prdPriceFloor_pos_of_pos_on_pos_val (M : LinearFisherMarket B G) {b₀ : B → G → ℝ}
    (hb₀_nn : ∀ i j, 0 ≤ b₀ i j) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) (j : G) :
    0 < prdPriceFloor M b₀ j :=
  prdPriceFloor_pos M (marketPrice_pos_of_pos_on_pos_val M hb₀_nn hb₀_pos) j

/-- Subset of `effectiveBidProfileSet M` on which all market prices are strictly positive. -/
def posPriceBidSet (M : LinearFisherMarket B G) : Set (B → G → ℝ) :=
  {b ∈ effectiveBidProfileSet M | ∀ j, 0 < marketPrice b j}

theorem posPriceBidSet_def (M : LinearFisherMarket B G) :
    posPriceBidSet M = {b ∈ effectiveBidProfileSet M | ∀ j, 0 < marketPrice b j} := by rfl

@[simp, grind =] theorem mem_posPriceBidSet_iff {M : LinearFisherMarket B G} {b : B → G → ℝ} :
    b ∈ posPriceBidSet M ↔ b ∈ effectiveBidProfileSet M ∧ ∀ j, 0 < marketPrice b j := by rfl

/-- Compact invariant subset of `effectiveBidProfileSet M` with prices bounded below by
`prdPriceFloor M b₀`. -/
def flooredBidSet (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) : Set (B → G → ℝ) :=
  {b ∈ effectiveBidProfileSet M | ∀ j, prdPriceFloor M b₀ j ≤ marketPrice b j}

theorem flooredBidSet_def (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) :
    flooredBidSet M b₀ =
      {b ∈ effectiveBidProfileSet M | ∀ j, prdPriceFloor M b₀ j ≤ marketPrice b j} := by rfl

@[simp, grind =] theorem mem_flooredBidSet_iff {M : LinearFisherMarket B G} {b₀ b : B → G → ℝ} :
    b ∈ flooredBidSet M b₀ ↔
      b ∈ effectiveBidProfileSet M ∧ ∀ j, prdPriceFloor M b₀ j ≤ marketPrice b j := by rfl

theorem isCompact_flooredBidSet (M : LinearFisherMarket B G) (b₀ : B → G → ℝ) :
    IsCompact (flooredBidSet M b₀) := by
  have hsub : flooredBidSet M b₀ = effectiveBidProfileSet M ∩
      ⋂ j : G, {b : B → G → ℝ | prdPriceFloor M b₀ j ≤ marketPrice b j} := by
    ext b; simp [flooredBidSet_def]
  rw [hsub]
  exact (isCompact_effectiveBidProfileSet M).inter_right (isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp continuous_marketPrice))

theorem flooredBidSet_subset_posPriceBidSet (M : LinearFisherMarket B G) {b₀ : B → G → ℝ}
    (hp₀ : ∀ j, 0 < marketPrice b₀ j) : flooredBidSet M b₀ ⊆ posPriceBidSet M :=
  fun _ hb ↦ ⟨hb.1, fun j ↦ (prdPriceFloor_pos M hp₀ j).trans_le (hb.2 j)⟩

/-- One-step price floor preservation under any subset PRD update `prdStep M v`. -/
theorem prdPriceFloor_le_marketPrice_prdStep (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hp : ∀ j, 0 < marketPrice b j) (j : G) :
    prdPriceFloor M b j ≤ marketPrice (prdStep M v b) j := by
  have hb_nn : ∀ i k, 0 ≤ b i k := fun i k ↦ (mem_effectiveBidProfileSet_iff.mp hb i).1 k
  set p_j := marketPrice b j; set m_j := goodMinBudgetVal M j
  have hpj_pos : 0 < p_j := hp j
  have hmj_pos : 0 < m_j := goodMinBudgetVal_pos M j
  set r := min (1 : ℝ) (m_j / p_j)
  have hterm : ∀ i : B, r * b i j ≤ prdStep M v b i j := fun i ↦ by
    by_cases hi : i ∈ v
    · rw [prdStep_apply_mem M hi]
      rcases (hb_nn i j).eq_or_lt with hbij0 | hbij_pos
      · rw [← hbij0, mul_zero]; exact (prdPlayerBid_mem_effectiveBidSet M hb i).1 j
      · have hval_pos : 0 < M.val i j := lt_of_le_of_ne (M.val_nonneg i j) fun ha0 ↦
          hbij_pos.ne' ((mem_effectiveBidProfileSet_iff.mp hb i).2.2 j ha0.symm)
        have hu_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb i
        have hmj_le : m_j ≤ M.budget i * M.val i j / buyerUtility M b i := by
          rw [le_div_iff₀ hu_pos]
          exact (mul_le_mul_of_nonneg_left (buyerUtility_le_one M hb_nn i) hmj_pos.le).trans
            ((mul_one m_j).le.trans (goodMinBudgetVal_le M hval_pos))
        rw [prdPlayerBid_def, tradingPostAlloc_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd hbij_pos h)]
        calc
          r * b i j ≤ (m_j / p_j) * b i j :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hbij_pos.le
          _ = m_j * (b i j / p_j) := by ring
          _ ≤ (M.budget i * M.val i j / buyerUtility M b i) * (b i j / p_j) :=
            mul_le_mul_of_nonneg_right hmj_le (div_nonneg hbij_pos.le hpj_pos.le)
          _ = M.budget i * (M.val i j * (b i j / p_j)) / buyerUtility M b i := by ring
    · rw [prdStep_apply_notMem M hi]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hb_nn i j)).trans_eq (one_mul _)
  have hsum : r * p_j ≤ marketPrice (prdStep M v b) j := by
    rw [show r * p_j = ∑ i, r * b i j by rw [← Finset.mul_sum, ← marketPrice_apply]]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hrp : prdPriceFloor M b j = r * p_j := by
    rw [prdPriceFloor_apply]; change min p_j m_j = r * p_j; dsimp only [r]
    rcases le_total p_j m_j with hpm | hmp
    · rw [min_eq_left hpm, min_eq_left ((one_le_div hpj_pos).mpr hpm), one_mul]
    · rw [min_eq_right hmp, min_eq_right ((div_le_one hpj_pos).mpr hmp),
        div_mul_cancel₀ _ hpj_pos.ne']
  rwa [hrp]

/-- Uniform positive price floor along any asynchronous PRD trajectory from `posPriceBidSet M`. -/
theorem prdPriceFloor_le_marketPrice_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M)
    (hp₀ : ∀ j, 0 < marketPrice b₀ j) (t : ℕ) (j : G) :
    prdPriceFloor M b₀ j ≤ marketPrice (prdTrajectory M A b₀ t) j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have hbt_eff := prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t
    have hbt_pos : ∀ k, 0 < marketPrice (prdTrajectory M A b₀ t) k :=
      fun k ↦ (prdPriceFloor_pos M hp₀ k).trans_le (ih k)
    rw [prdTrajectory_succ]
    refine le_trans ?_ (prdPriceFloor_le_marketPrice_prdStep M (A t) hbt_eff hbt_pos j)
    rw [prdPriceFloor_apply, prdPriceFloor_apply]; exact le_min (ih j) (min_le_right _ _)

/-- Every iterate of `prdTrajectory` from `posPriceBidSet M` lies in `flooredBidSet M b₀`. -/
theorem prdTrajectory_mem_flooredBidSet (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M)
    (hp₀ : ∀ j, 0 < marketPrice b₀ j) (t : ℕ) :
    prdTrajectory M A b₀ t ∈ flooredBidSet M b₀ :=
  mem_flooredBidSet_iff.mpr ⟨prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t,
    prdPriceFloor_le_marketPrice_prdTrajectory M A hb₀ hp₀ t⟩

/-- `prdStep M v` maps `posPriceBidSet M` into `posPriceBidSet M`. -/
theorem prdStep_mapsTo_posPriceBidSet (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) : Set.MapsTo (prdStep M v) (posPriceBidSet M) (posPriceBidSet M) :=
  fun _ hb ↦ mem_posPriceBidSet_iff.mpr ⟨prdStep_mem_effectiveBidProfileSet M hb.1,
    fun j ↦ (marketPrice_prdStep_pos_iff M v hb.1 j).mpr (hb.2 j)⟩

omit [Fintype G] in
/-- On nonnegative bid profiles, `tradingPostAlloc b i j = b i j / marketPrice b j` holds
unconditionally (including when `b i j = 0`). -/
theorem tradingPostAlloc_eq_div_of_nonneg {b : B → G → ℝ} (hb_nn : ∀ i j, 0 ≤ b i j)
    (i : B) (j : G) : tradingPostAlloc b i j = b i j / marketPrice b j := by
  rw [tradingPostAlloc_def]; split_ifs with hpos
  · rfl
  · simp [le_antisymm (not_lt.mp hpos) (hb_nn i j)]

/-- Continuity of `buyerUtility M · i` on `posPriceBidSet M`. -/
theorem continuousOn_buyerUtility_posPrice (M : LinearFisherMarket B G) (i : B) :
    ContinuousOn (fun b ↦ buyerUtility M b i) (posPriceBidSet M) := by
  have hcont : ContinuousOn
      (fun b : B → G → ℝ ↦ ∑ j, M.val i j * (b i j / marketPrice b j)) (posPriceBidSet M) := by
    simp_rw [marketPrice_apply]
    fun_prop (disch := intro b hb; exact ((mem_posPriceBidSet_iff.mp hb).2 _).ne')
  refine hcont.congr fun b hb ↦ ?_
  rw [buyerUtility_def, bundleUtility_def]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (M.val i j * ·) (tradingPostAlloc_eq_div_of_nonneg
    (fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hb.1 k).1 l) i j)

private lemma continuousOn_prdPlayerBid_posPrice (M : LinearFisherMarket B G) (i : B) :
    ContinuousOn (fun b ↦ prdPlayerBid M b i) (posPriceBidSet M) := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  have hdiv : ContinuousOn
      (fun b : B → G → ℝ ↦ M.budget i * (M.val i j * (b i j / marketPrice b j)))
      (posPriceBidSet M) := by
    simp_rw [marketPrice_apply]
    fun_prop (disch := intro b hb; exact ((mem_posPriceBidSet_iff.mp hb).2 _).ne')
  refine (hdiv.div (continuousOn_buyerUtility_posPrice M i) fun b hb ↦
    (buyerUtility_pos_of_mem_effectiveBidProfileSet M hb.1 i).ne').congr fun b hb ↦ ?_
  rw [prdPlayerBid_def,
    tradingPostAlloc_eq_div_of_nonneg (fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hb.1 k).1 l)]
  rfl

/-- Continuity of subset PRD updates `prdStep M v` on `posPriceBidSet M`. -/
theorem continuousOn_prdStep_posPrice (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) : ContinuousOn (prdStep M v) (posPriceBidSet M) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  by_cases hi : i ∈ v
  · rw [show (fun b ↦ prdStep M v b i) = fun b ↦ prdPlayerBid M b i from
      funext fun _ ↦ prdStep_apply_mem M hi]
    exact continuousOn_prdPlayerBid_posPrice M i
  · rw [show (fun b ↦ prdStep M v b i) = fun b ↦ b i from
      funext fun _ ↦ prdStep_apply_notMem M hi]
    exact (continuous_apply i).continuousOn

end PriceFloorAndContinuity

/-! ### 2. Distance-from-Equilibrium Lemma -/

section DistanceFromEquilibrium

/-- Canonical Euclidean (`ℓ_2`) embedding of bid profiles `B → G → ℝ`. -/
def toEuclideanProfile {B G : Type*} (b : B → G → ℝ) :
    PiLp 2 (fun _ : B ↦ PiLp 2 (fun _ : G ↦ ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (b i)

theorem toEuclideanProfile_def {B G : Type*} (b : B → G → ℝ) :
    toEuclideanProfile b = WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (b i) := by rfl

theorem continuous_toEuclideanProfile {B G : Type*} :
    Continuous (toEuclideanProfile (B := B) (G := G)) := by
  rw [show (toEuclideanProfile (B := B) (G := G)) =
      fun b ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (b i) from funext toEuclideanProfile_def]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_apply i))

theorem toEuclideanProfile_injective {B G : Type*} :
    Function.Injective (toEuclideanProfile (B := B) (G := G)) := by
  intro b₁ b₂ h; ext i j; rw [toEuclideanProfile_def, toEuclideanProfile_def] at h
  exact congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp h) i)) j

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma dist_lt_of_potentialPhi_gt_aux (M : LinearFisherMarket B G)
    {d : (B → G → ℝ) → ℝ} (hd_cont : Continuous d)
    (hd_zero : ∀ b, IsMarketEquilibriumBid M b → d b = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ effectiveBidProfileSet M,
      potentialPhiMax M - δ < potentialPhi M b → d b < ε := by
  let C : Set (B → G → ℝ) := effectiveBidProfileSet M ∩ {b | ε ≤ d b}
  have hC : IsCompact C :=
    (isCompact_effectiveBidProfileSet M).inter_right (isClosed_le continuous_const hd_cont)
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨1, zero_lt_one, fun b hb _ ↦ ?_⟩
    by_contra hge; exact hC_empty.subset ⟨hb, not_lt.mp hge⟩
  · obtain ⟨b₀, hb₀, hmax⟩ := hC.exists_isMaxOn hC_ne (continuous_potentialPhi M).continuousOn
    have hb₀_ge : ε ≤ d b₀ := hb₀.2
    have hlt := potentialPhi_lt_potentialPhiMax_of_not_isMarketEquilibriumBid M hb₀.1
      fun hME ↦ by linarith [hd_zero b₀ hME]
    refine ⟨potentialPhiMax M - potentialPhi M b₀, sub_pos.mpr hlt, fun b hb hphi ↦ ?_⟩
    by_contra hge; linarith [isMaxOn_iff.mp hmax b ⟨hb, not_lt.mp hge⟩]

/-- Near-maximal `potentialPhi` on `effectiveBidProfileSet M` forces small `Metric.infDist` to the
set of market equilibrium bid profiles. -/
theorem infDist_lt_of_potentialPhi_gt (M : LinearFisherMarket B G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ effectiveBidProfileSet M, potentialPhiMax M - δ < potentialPhi M b →
      Metric.infDist b {b_star | IsMarketEquilibriumBid M b_star} < ε :=
  dist_lt_of_potentialPhi_gt_aux M
    (Metric.continuous_infDist_pt {b_star | IsMarketEquilibriumBid M b_star})
    (fun _ hME ↦ Metric.infDist_zero_of_mem hME) hε

/-- Near-maximal `potentialPhi` on `effectiveBidProfileSet M` forces small Euclidean (`ℓ_2`)
`Metric.infDist` to the set of market equilibrium bid profiles. -/
theorem euclidean_infDist_lt_of_potentialPhi_gt (M : LinearFisherMarket B G) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ effectiveBidProfileSet M, potentialPhiMax M - δ < potentialPhi M b →
      Metric.infDist (toEuclideanProfile b)
        (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star}) < ε :=
  dist_lt_of_potentialPhi_gt_aux M ((Metric.continuous_infDist_pt
    (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star})).comp
    continuous_toEuclideanProfile) (fun b hME ↦ Metric.infDist_zero_of_mem ⟨b, hME, rfl⟩) hε

end DistanceFromEquilibrium

/-! ### 3. Stable-Set and Finite-Composition Potential Gain Lemmas (Appendix D) -/

section StableSetAndComposition

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Whenever `A \ stableSet M b` is nonempty for `b ∈ effectiveBidProfileSet M`, `prdStep M A b`
strictly increases `potentialPhi M`. -/
theorem potentialPhi_lt_prdStep_of_sdiff_stableSet_nonempty (M : LinearFisherMarket B G)
    [DecidableEq B] {A : Finset B} {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hne : (A \ stableSet M b).Nonempty) : potentialPhi M b < potentialPhi M (prdStep M A b) := by
  refine potentialPhi_lt_prdStep M A hb fun heq ↦ ?_
  obtain ⟨i, hi⟩ := hne
  exact (Finset.mem_sdiff.mp hi).2
    (((prdStep_eq_self_iff_subset_stableSet M A b).mp heq) (Finset.mem_sdiff.mp hi).1)

/-- Nonemptiness of `A \ stableSet M b` entails `potentialPhi M b < potentialPhiMax M`. -/
theorem potentialPhi_lt_potentialPhiMax_of_sdiff_stableSet_nonempty (M : LinearFisherMarket B G)
    [DecidableEq B] {A : Finset B} {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M)
    (hne : (A \ stableSet M b).Nonempty) : potentialPhi M b < potentialPhiMax M :=
  (potentialPhi_lt_prdStep_of_sdiff_stableSet_nonempty M hb hne).trans_le
    (potentialPhi_le_potentialPhiMax M (prdStep_mem_effectiveBidProfileSet M hb))

/-- Uniform neighborhood persistence of strict potential gain across all subsets `A` with
`(A \ stableSet M b_star).Nonempty`. -/
theorem exists_delta_potentialPhi_lt_prdStep (M : LinearFisherMarket B G) [DecidableEq B]
    {b_star : B → G → ℝ} (hb_star : b_star ∈ posPriceBidSet M) :
    ∃ δ > 0, ∀ b ∈ posPriceBidSet M, dist b b_star ≤ δ → ∀ A : Finset B,
      (A \ stableSet M b_star).Nonempty →
        potentialPhi M b_star < potentialPhi M (prdStep M A b) := by
  have hsingle : ∀ A : Finset B, ∃ δ > 0, ∀ b ∈ posPriceBidSet M, dist b b_star ≤ δ →
      (A \ stableSet M b_star).Nonempty →
        potentialPhi M b_star < potentialPhi M (prdStep M A b) := fun A ↦ by
    by_cases hA : (A \ stableSet M b_star).Nonempty
    · have hα_pos : 0 < potentialPhi M (prdStep M A b_star) - potentialPhi M b_star :=
        sub_pos.mpr (potentialPhi_lt_prdStep_of_sdiff_stableSet_nonempty M hb_star.1 hA)
      have hcont :=
        (continuous_potentialPhi M).comp_continuousOn (continuousOn_prdStep_posPrice M A)
      obtain ⟨δ', hδ'_pos, hδ'⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont b_star hb_star) _ (half_pos hα_pos)
      refine ⟨δ' / 2, half_pos hδ'_pos, fun b hb hdist _ ↦ ?_⟩
      have hclose := Real.dist_eq _ _ ▸ hδ' hb (hdist.trans_lt (half_lt_self hδ'_pos))
      dsimp only [Function.comp_apply] at hclose
      linarith [(abs_lt.mp hclose).1]
    · exact ⟨1, zero_lt_one, fun _ _ _ h ↦ absurd h hA⟩
  choose δ_fn hδ_pos hδ_spec using hsingle
  refine ⟨(Finset.univ : Finset (Finset B)).inf' Finset.univ_nonempty δ_fn,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun A _ ↦ hδ_pos A, fun b hb hdist A hA ↦
      hδ_spec A b hb (hdist.trans (Finset.inf'_le δ_fn (Finset.mem_univ A))) hA⟩

/-- Uniform potential gain after composing with any map from a finite family `F` of continuous
`posPriceBidSet`-preserving functions fixing `b_star`. -/
theorem exists_eps_potentialPhi_lt_prdStep_comp (M : LinearFisherMarket B G) [DecidableEq B]
    {b_star : B → G → ℝ} (hb_star : b_star ∈ posPriceBidSet M)
    (F : Finset ((B → G → ℝ) → (B → G → ℝ))) (hcont : ∀ f ∈ F, ContinuousOn f (posPriceBidSet M))
    (hmaps : ∀ f ∈ F, Set.MapsTo f (posPriceBidSet M) (posPriceBidSet M))
    (hfix : ∀ f ∈ F, f b_star = b_star) :
    ∃ ε > 0, ∀ b ∈ posPriceBidSet M, dist b b_star ≤ ε → ∀ f ∈ F, ∀ A : Finset B,
      (A \ stableSet M b_star).Nonempty →
        potentialPhi M b_star < potentialPhi M (prdStep M A (f b)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_potentialPhi_lt_prdStep M hb_star
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ f hf ↦ absurd hf (Finset.notMem_empty f)⟩
  · have hper_f : ∀ f : (B → G → ℝ) → (B → G → ℝ), ∃ ε > 0,
        f ∈ F → ∀ b ∈ posPriceBidSet M, dist b b_star ≤ ε → dist (f b) b_star ≤ δ := fun f ↦ by
      by_cases hf : f ∈ F
      · obtain ⟨ε', hε'_pos, hε'⟩ :=
          Metric.continuousWithinAt_iff.mp ((hcont f hf) b_star hb_star) δ hδ_pos
        refine ⟨ε' / 2, half_pos hε'_pos, fun _ b hb hdist ↦ ?_⟩
        have hd := hε' hb (hdist.trans_lt (half_lt_self hε'_pos))
        rw [hfix f hf] at hd; exact hd.le
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hf⟩
    choose ε_fn hε_pos hε_spec using hper_f
    refine ⟨F.inf' hF_ne ε_fn, (Finset.lt_inf'_iff hF_ne).mpr fun f _ ↦ hε_pos f,
      fun b hb hdist f hf A hA ↦
        hδ (f b) (hmaps f hf hb) (hε_spec f hf b hb (hdist.trans (Finset.inf'_le ε_fn hf))) A hA⟩

end StableSetAndComposition

/-! ### 4. Condensation-Point Exclusion and Convergence -/

section AsynchronousConvergence

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma monotone_le_of_mapClusterPt {u : ℕ → ℝ} (hmono : Monotone u) {L : ℝ}
    (hcluster : MapClusterPt L atTop u) (t : ℕ) : u t ≤ L := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hkt, hk_ball⟩ :=
    Filter.frequently_atTop.mp (hcluster.frequently (Metric.ball_mem_nhds L (sub_pos.mpr hlt))) t
  rw [Real.dist_eq] at hk_ball; linarith [hmono hkt, (abs_lt.mp hk_ball).2]

private noncomputable def prdCompLayer (M : LinearFisherMarket B G) [DecidableEq B]
    (allowed : Finset (Finset B)) : ℕ → Finset ((B → G → ℝ) → (B → G → ℝ))
  | 0 => {id}
  | k + 1 => by
    classical
    exact (prdCompLayer M allowed k).biUnion fun f ↦ allowed.image fun S ↦ prdStep M S ∘ f

private lemma prdCompLayer_props (M : LinearFisherMarket B G) [DecidableEq B]
    {b_star : B → G → ℝ} : ∀ (k : ℕ) (f : (B → G → ℝ) → (B → G → ℝ)),
      f ∈ prdCompLayer M (stableSet M b_star).powerset k → ContinuousOn f (posPriceBidSet M) ∧
        Set.MapsTo f (posPriceBidSet M) (posPriceBidSet M) ∧ f b_star = b_star
  | 0, f, hf => by rw [Finset.mem_singleton.mp hf]; exact ⟨continuousOn_id, fun _ hx ↦ hx, rfl⟩
  | k + 1, f, hf => by
    classical
    simp only [prdCompLayer] at hf
    obtain ⟨g, hg, hf_img⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hf_img
    obtain ⟨hg_cont, hg_maps, hg_fix⟩ := prdCompLayer_props M k g hg
    refine ⟨(continuousOn_prdStep_posPrice M S).comp hg_cont hg_maps,
      (prdStep_mapsTo_posPriceBidSet M S).comp hg_maps, ?_⟩
    simp only [Function.comp_apply, hg_fix]
    exact (prdStep_eq_self_iff_subset_stableSet M S b_star).mpr (Finset.mem_powerset.mp hS)

private lemma prdCompLayer_traj (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) (b₀ : B → G → ℝ) (allowed : Finset (Finset B)) (t₀ : ℕ) :
    ∀ m, (∀ j < m, A (t₀ + j) ∈ allowed) →
      ∃ f ∈ prdCompLayer M allowed m, prdTrajectory M A b₀ (t₀ + m) = f (prdTrajectory M A b₀ t₀)
  | 0, _ => ⟨id, Finset.mem_singleton_self id, rfl⟩
  | m + 1, hall => by
    classical
    obtain ⟨g, hg, htraj_m⟩ :=
      prdCompLayer_traj M A b₀ allowed t₀ m fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
    have hAm : A (t₀ + m) ∈ allowed := hall m (Nat.lt_succ_self m)
    refine ⟨prdStep M (A (t₀ + m)) ∘ g, ?_, ?_⟩
    · simp only [prdCompLayer]
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hAm⟩
    · rw [← Nat.add_assoc, prdTrajectory_succ, Function.comp_apply, ← htraj_m]

/-- Under a `T`-live schedule starting in `posPriceBidSet M`, every cluster point `b_star` of
`prdTrajectory M A b₀` lies in `flooredBidSet M b₀` and has `stableSet M b_star = Finset.univ`. -/
theorem stableSet_eq_univ_of_mapClusterPt_prdTrajectory (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ b_star : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hp₀ : ∀ j, 0 < marketPrice b₀ j)
    (hcluster : MapClusterPt b_star atTop (prdTrajectory M A b₀)) :
    b_star ∈ flooredBidSet M b₀ ∧ stableSet M b_star = Finset.univ := by
  classical
  set b_traj := prdTrajectory M A b₀
  have hb_star_floor : b_star ∈ flooredBidSet M b₀ :=
    (isCompact_flooredBidSet M b₀).isClosed.mem_of_mapClusterPt hcluster
      (Filter.Eventually.of_forall (prdTrajectory_mem_flooredBidSet M A hb₀ hp₀))
  have hb_star_pos := flooredBidSet_subset_posPriceBidSet M hp₀ hb_star_floor
  refine ⟨hb_star_floor, ?_⟩
  by_contra hne_univ
  obtain ⟨i₀, _, hi₀_not⟩ : ∃ i₀ ∈ (Finset.univ : Finset B), i₀ ∉ stableSet M b_star := by
    by_contra hall; push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr fun i ↦ hall i (Finset.mem_univ i))
  let allowed := (stableSet M b_star).powerset
  let F := (Finset.range T).biUnion (prdCompLayer M allowed)
  have hF : ∀ f ∈ F, ContinuousOn f (posPriceBidSet M) ∧
      Set.MapsTo f (posPriceBidSet M) (posPriceBidSet M) ∧ f b_star = b_star := fun f hf ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hf; exact prdCompLayer_props M k f hk
  obtain ⟨ε, hε_pos, hε⟩ := exists_eps_potentialPhi_lt_prdStep_comp M hb_star_pos F
    (fun f hf ↦ (hF f hf).1) (fun f hf ↦ (hF f hf).2.1) (fun f hf ↦ (hF f hf).2.2)
  obtain ⟨t₀, _, ht₀_ball⟩ :=
    Filter.frequently_atTop.mp (hcluster.frequently (Metric.ball_mem_nhds b_star hε_pos)) 0
  obtain ⟨tStar, ht₀_le, htStar_lt, hi₀_mem⟩ := hlive.2 i₀ t₀
  have hnot_tStar : ¬ (A (t₀ + (tStar - t₀)) ⊆ stableSet M b_star) := by
    rw [Nat.add_sub_of_le ht₀_le]; exact fun hsub ↦ hi₀_not (hsub hi₀_mem)
  have hex : ∃ m, ¬ (A (t₀ + m) ⊆ stableSet M b_star) := ⟨tStar - t₀, hnot_tStar⟩
  let k := Nat.find hex
  have hk_lt_T : k < T := by have := Nat.find_min' hex hnot_tStar; omega
  have hsdiff_ne : (A (t₀ + k) \ stableSet M b_star).Nonempty := by
    by_contra hempty
    exact Nat.find_spec hex
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty))
  obtain ⟨f_k, hfk_layer, hfk_eq⟩ := prdCompLayer_traj M A b₀ allowed t₀ k fun j hj ↦
    Finset.mem_powerset.mpr (not_not.mp (Nat.find_min hex hj))
  have hfk_F : f_k ∈ F := Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_T, hfk_layer⟩
  have hbt₀_pos :=
    flooredBidSet_subset_posPriceBidSet M hp₀ (prdTrajectory_mem_flooredBidSet M A hb₀ hp₀ t₀)
  have hgt : potentialPhi M b_star < potentialPhi M (b_traj (t₀ + k + 1)) := by
    change potentialPhi M b_star < potentialPhi M (prdTrajectory M A b₀ ((t₀ + k) + 1))
    rw [prdTrajectory_succ, hfk_eq]
    exact hε (b_traj t₀) hbt₀_pos ht₀_ball.le f_k hfk_F (A (t₀ + k)) hsdiff_ne
  linarith [monotone_le_of_mapClusterPt (monotone_potentialPhi_prdTrajectory M A hb₀)
    (hcluster.continuousAt_comp (continuous_potentialPhi M).continuousAt) (t₀ + k + 1)]

/-- Quantitative quadratic lower bound on the potential gain of a subset PRD step. -/
theorem sq_sub_le_potentialPhi_prdStep_sub (M : LinearFisherMarket B G) [DecidableEq B]
    (v : Finset B) {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (i : B) (j : G) :
    (prdStep M v b i j - b i j) ^ 2 ≤
      2 * M.budget i * (potentialPhi M (prdStep M v b) - potentialPhi M b) := by
  set q := prdStep M v b
  have hq : q ∈ effectiveBidProfileSet M := prdStep_mem_effectiveBidProfileSet M hb
  have hb_nn : ∀ k l, 0 ≤ b k l := fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hb k).1 l
  have hq_nn : ∀ k l, 0 ≤ q k l := fun k l ↦ (mem_effectiveBidProfileSet_iff.mp hq k).1 l
  by_cases hi : i ∈ v
  · have hgap1 :
        0 ≤ bidKLDiv v q b - InformationTheory.discreteKLDiv (marketPrice q) (marketPrice b) :=
      sub_nonneg.mpr (priceKL_le_bidKLDiv hq_nn hb_nn (fun k hk ↦ prdStep_apply_notMem M hk)
        (fun k _ l hpos ↦ (prdStep_pos_iff M v hb k l).mp hpos))
    have hphi_ge_kl : bidKLDiv v b q ≤ potentialPhi M q - potentialPhi M b := by
      linarith [potentialPhi_prdStep_sub M v hb]
    have hrow_nn : ∀ k ∈ v, 0 ≤ InformationTheory.discreteKLDiv (b k) (q k) := fun k _ ↦
      InformationTheory.discreteKLDiv_nonneg_of_sum_le (hb_nn k) (hq_nn k)
        (by rw [(mem_effectiveBidProfileSet_iff.mp hb k).2.1,
              (mem_effectiveBidProfileSet_iff.mp hq k).2.1])
        fun l hq0 ↦ le_antisymm
          (not_lt.mp fun hb_pos ↦ ((prdStep_pos_iff M v hb k l).mpr hb_pos).ne' hq0)
          (hb_nn k l)
    have hrow_le : InformationTheory.discreteKLDiv (b i) (q i) ≤ bidKLDiv v b q := by
      rw [bidKLDiv_eq_sum_discreteKLDiv]; exact Finset.single_le_sum hrow_nn hi
    have hbud_b : ∑ l, b i l = M.budget i := (mem_effectiveBidProfileSet_iff.mp hb i).2.1
    have hbud_q : ∑ l, q i l = M.budget i := (mem_effectiveBidProfileSet_iff.mp hq i).2.1
    have hrew : InformationTheory.discreteKLDiv (b i) (q i) =
        ∑ l, (b i l * Real.log (b i l / q i l) + q i l - b i l) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hbud_b, hbud_q,
        InformationTheory.discreteKLDiv_eq_sum]
      ring
    have hterm_sq : ∀ l : G, (q i l - b i l) ^ 2 / (2 * M.budget i) ≤
        b i l * Real.log (b i l / q i l) + q i l - b i l := fun l ↦ by
      rcases (hq_nn i l).eq_or_lt with hq0 | hq_pos
      · have hb0 : b i l = 0 := le_antisymm
          (not_lt.mp fun hp ↦ ((prdStep_pos_iff M v hb i l).mpr hp).ne hq0) (hb_nn i l)
        simp [← hq0, hb0]
      · have hbreg := sq_div_two_max_le_negMulLog_bregman (hb_nn i l) hq_pos
        have hrhs : (q i l + Real.negMulLog (q i l)) - (b i l + Real.negMulLog (b i l)) +
            Real.log (q i l) * (q i l - b i l) =
            b i l * Real.log (b i l / q i l) + q i l - b i l := by
          rcases (hb_nn i l).eq_or_lt with hb0 | hb_pos
          · simp only [← hb0, Real.negMulLog_def]; ring
          · simp only [Real.negMulLog_def]; rw [Real.log_div hb_pos.ne' hq_pos.ne']; ring
        rw [hrhs] at hbreg
        have hmax_pos : 0 < max (b i l) (q i l) := lt_of_lt_of_le hq_pos (le_max_right _ _)
        have hmax_le : max (b i l) (q i l) ≤ M.budget i := max_le
          ((Finset.single_le_sum (fun m _ ↦ hb_nn i m) (Finset.mem_univ l)).trans_eq hbud_b)
          ((Finset.single_le_sum (fun m _ ↦ hq_nn i m) (Finset.mem_univ l)).trans_eq hbud_q)
        exact (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two hmax_pos)
          (mul_le_mul_of_nonneg_left hmax_le zero_le_two)).trans hbreg
    have hterm_nn : ∀ l ∈ (Finset.univ : Finset G),
        0 ≤ b i l * Real.log (b i l / q i l) + q i l - b i l :=
      fun l _ ↦ (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (M.budget_pos i).le)).trans
        (hterm_sq l)
    have hj_le : (q i j - b i j) ^ 2 / (2 * M.budget i) ≤ potentialPhi M q - potentialPhi M b :=
      (hterm_sq j).trans ((Finset.single_le_sum hterm_nn (Finset.mem_univ j)).trans
        (hrew ▸ hrow_le.trans hphi_ge_kl))
    linarith [(div_le_iff₀ (mul_pos zero_lt_two (M.budget_pos i))).mp hj_le]
  · have hq_eq : q i j = b i j := congrFun (prdStep_apply_notMem M hi) j
    rw [hq_eq, sub_self, sq, mul_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (M.budget_pos i).le)
      (sub_nonneg.mpr (potentialPhi_le_prdStep M v hb))

/-- Along any asynchronous PRD trajectory in `effectiveBidProfileSet M`, consecutive step
distances converge to `0`. -/
theorem tendsto_dist_succ_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Tendsto (fun t ↦ dist (prdTrajectory M A b₀ (t + 1)) (prdTrajectory M A b₀ t))
      atTop (𝓝 0) := by
  set b_traj := prdTrajectory M A b₀
  have hbdd : BddAbove (Set.range fun t ↦ potentialPhi M (b_traj t)) := ⟨potentialPhiMax M, by
    rintro _ ⟨t, rfl⟩
    exact potentialPhi_le_potentialPhiMax M (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t)⟩
  have hphi_tend := tendsto_atTop_ciSup (monotone_potentialPhi_prdTrajectory M A hb₀) hbdd
  have hdiff_tend : Tendsto (fun t ↦ potentialPhi M (b_traj (t + 1)) - potentialPhi M (b_traj t))
      atTop (𝓝 0) := by
    have h := (hphi_tend.comp (tendsto_add_atTop_nat 1)).sub hphi_tend; rwa [sub_self] at h
  suffices hsub : Tendsto (fun t ↦ b_traj (t + 1) - b_traj t) atTop (𝓝 0) by
    simpa [dist_eq_norm] using hsub.norm
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  have hub_comp :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hdiff_tend.const_mul (2 * M.budget i))
  rw [mul_zero, Real.sqrt_zero] at hub_comp
  have habs : Tendsto (fun t ↦ |b_traj (t + 1) i j - b_traj t i j|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_comp (fun _ ↦ abs_nonneg _)
      fun t ↦ (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt (sq_sub_le_potentialPhi_prdStep_sub
        M (A t) (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t) i j)
  simpa [Pi.sub_apply] using tendsto_zero_iff_norm_tendsto_zero.mpr habs

private lemma bangPerBuck_eq_of_mem_stableSet (M : LinearFisherMarket B G) [DecidableEq B]
    {z : B → G → ℝ} (hz : z ∈ posPriceBidSet M) {i : B} (hi : i ∈ stableSet M z)
    {j : G} (hzij : 0 < z i j) :
    M.val i j / marketPrice z j = buyerUtility M z i / M.budget i := by
  obtain ⟨hz_eff, hp⟩ := mem_posPriceBidSet_iff.mp hz
  have heval : prdPlayerBid M z i j = z i j := by
    rw [← prdStep_apply_mem M (Finset.mem_singleton_self i), (mem_stableSet_iff M).mp hi]
  rw [prdPlayerBid_def, tradingPostAlloc_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hzij h)] at heval
  have hp_pos := hp j
  have hu_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hz_eff i
  have hB_pos := M.budget_pos i
  field_simp [hp_pos.ne', hu_pos.ne', hB_pos.ne', hzij.ne'] at heval ⊢; linarith

/-- Stationary profiles in `posPriceBidSet M` (`stableSet = Finset.univ`) with identical strict
bid supports induce identical market prices and buyer utilities. -/
theorem marketPrice_and_buyerUtility_eq_of_same_support (M : LinearFisherMarket B G)
    [DecidableEq B] {z z' : B → G → ℝ} (hz : z ∈ posPriceBidSet M) (hz' : z' ∈ posPriceBidSet M)
    (hstab : stableSet M z = Finset.univ) (hstab' : stableSet M z' = Finset.univ)
    (hsupp : ∀ i j, 0 < z i j ↔ 0 < z' i j) :
    marketPrice z = marketPrice z' ∧ buyerUtility M z = buyerUtility M z' := by
  have hlin_zero : ∀ {w w' : B → G → ℝ}, w ∈ posPriceBidSet M → w' ∈ posPriceBidSet M →
      stableSet M w = Finset.univ → (∀ i j, 0 < w i j ↔ 0 < w' i j) →
      potentialLinearApprox M Finset.univ w' w = potentialPhi M w := by
    intro w w' hw hw' hsw hsp
    rw [potentialLinearApprox_def]
    suffices hsum0 :
        ∑ i ∈ Finset.univ, ∑ j, Real.log (M.val i j / marketPrice w j) * (w' i j - w i j) = 0 by
      linarith
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hw_nn := (mem_effectiveBidProfileSet_iff.mp hw.1 i).1
    have hw'_nn := (mem_effectiveBidProfileSet_iff.mp hw'.1 i).1
    have hterm : ∀ j, Real.log (M.val i j / marketPrice w j) * (w' i j - w i j) =
        Real.log (buyerUtility M w i / M.budget i) * (w' i j - w i j) := fun j ↦ by
      rcases (hw_nn j).eq_or_lt with hw0 | hw_pos
      · simp [← hw0, le_antisymm (not_lt.mp fun hpos ↦ ((hsp i j).mpr hpos).ne hw0) (hw'_nn j)]
      · rw [bangPerBuck_eq_of_mem_stableSet M hw (hsw ▸ Finset.mem_univ i) hw_pos]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (mem_effectiveBidProfileSet_iff.mp hw'.1 i).2.1,
      (mem_effectiveBidProfileSet_iff.mp hw.1 i).2.1, sub_self, mul_zero]
  have hdec1 := potentialPhi_eq_linearApprox_sub_priceKL_of_pos_price M Finset.univ hz'.1 hz.1
    (fun i hi ↦ absurd (Finset.mem_univ i) hi) hz.2
  have hdec2 := potentialPhi_eq_linearApprox_sub_priceKL_of_pos_price M Finset.univ hz.1 hz'.1
    (fun i hi ↦ absurd (Finset.mem_univ i) hi) hz'.2
  rw [hlin_zero hz hz' hstab hsupp] at hdec1
  rw [hlin_zero hz' hz hstab' (fun i j ↦ (hsupp i j).symm)] at hdec2
  have hz_bid : z ∈ bidProfileSet M := mem_bidProfileSet_iff.mpr fun i ↦
    effectiveBidSet_subset_bidSet M i (mem_effectiveBidProfileSet_iff.mp hz.1 i)
  have hz'_bid : z' ∈ bidProfileSet M := mem_bidProfileSet_iff.mpr fun i ↦
    effectiveBidSet_subset_bidSet M i (mem_effectiveBidProfileSet_iff.mp hz'.1 i)
  have hsum_p : ∑ j, marketPrice z j = ∑ j, marketPrice z' j := by
    rw [sum_marketPrice_eq_totalBudget hz_bid, sum_marketPrice_eq_totalBudget hz'_bid]
  have hkl1_nn : 0 ≤ InformationTheory.discreteKLDiv (marketPrice z') (marketPrice z) :=
    InformationTheory.discreteKLDiv_nonneg_of_sum_le
      (fun j ↦ (hz'.2 j).le) (fun j ↦ (hz.2 j).le) hsum_p.le
      (fun j hj ↦ absurd hj (hz.2 j).ne')
  have hkl2_nn : 0 ≤ InformationTheory.discreteKLDiv (marketPrice z) (marketPrice z') :=
    InformationTheory.discreteKLDiv_nonneg_of_sum_le
      (fun j ↦ (hz.2 j).le) (fun j ↦ (hz'.2 j).le) hsum_p.symm.le
      (fun j hj ↦ absurd hj (hz'.2 j).ne')
  have hp_eq : marketPrice z = marketPrice z' :=
    (discreteKLDiv_eq_zero_iff (fun j ↦ (hz.2 j).le) (fun j ↦ (hz'.2 j).le)
      (fun j _ ↦ hz'.2 j) hsum_p).mp (by linarith)
  refine ⟨hp_eq, funext fun i ↦ ?_⟩
  have hzi := mem_effectiveBidProfileSet_iff.mp hz.1 i
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < z i j := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j, z i j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hzi.1 j)
    linarith [hzi.2.1, M.budget_pos i]
  have h1 := bangPerBuck_eq_of_mem_stableSet M hz (hstab ▸ Finset.mem_univ i) hj₀
  have h2 :=
    bangPerBuck_eq_of_mem_stableSet M hz' (hstab' ▸ Finset.mem_univ i) ((hsupp i j₀).mp hj₀)
  rw [hp_eq] at h1; exact (div_left_inj₀ (M.budget_pos i).ne').mp (h1.symm.trans h2)

private lemma finite_stationary_price_buyerUtility_image (M : LinearFisherMarket B G)
    [DecidableEq B] :
    ((fun z ↦ (marketPrice z, buyerUtility M z)) ''
      {z ∈ posPriceBidSet M | stableSet M z = Finset.univ}).Finite := by
  classical
  let Z : Set (B → G → ℝ) := {z ∈ posPriceBidSet M | stableSet M z = Finset.univ}
  let supp : (B → G → ℝ) → Set (B × G) := fun z ↦ {p : B × G | 0 < z p.1 p.2}
  let rep : Set (B × G) → (G → ℝ) × (B → ℝ) := fun S ↦
    if h : ∃ z ∈ Z, supp z = S then (marketPrice h.choose, buyerUtility M h.choose) else (0, 0)
  refine (Set.finite_range rep).subset ?_
  rintro _ ⟨z, hz, rfl⟩; refine ⟨supp z, ?_⟩; dsimp only [rep]; split_ifs with h
  · obtain ⟨hw_Z, hw_supp⟩ := h.choose_spec
    obtain ⟨hp, hu⟩ := marketPrice_and_buyerUtility_eq_of_same_support M hw_Z.1 hz.1 hw_Z.2 hz.2
      (fun i j ↦ Set.ext_iff.mp hw_supp (i, j))
    exact Prod.ext hp hu
  · exact absurd ⟨z, hz, rfl⟩ h

private lemma tendsto_of_dist_succ_tendsto_zero_of_finite_clusterPts {Y : Type*} [MetricSpace Y]
    {C F : Set Y} (hC : IsCompact C) (hF : F.Finite) {y : ℕ → Y} (hy : ∀ t, y t ∈ C)
    (hstep : Tendsto (fun t ↦ dist (y (t + 1)) (y t)) atTop (𝓝 0))
    (hcluster : ∀ z, MapClusterPt z atTop y → z ∈ F)
    {y_star : Y} (hy_star : MapClusterPt y_star atTop y) : Tendsto y atTop (𝓝 y_star) := by
  refine hC.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall hy) fun z _ hz_cl ↦ ?_
  by_contra hne
  have hz_F' : z ∈ F \ {y_star} := ⟨hcluster z hz_cl, hne⟩
  have hF'_fin : (F \ {y_star}).Finite := hF.sdiff
  have hF'_ne : hF'_fin.toFinset.Nonempty := hF'_fin.toFinset_nonempty.mpr ⟨z, hz_F'⟩
  let d_min : ℝ := hF'_fin.toFinset.inf' hF'_ne (fun w ↦ dist w y_star)
  have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hF'_ne).mpr fun w hw ↦
    dist_pos.mpr (hF'_fin.mem_toFinset.mp hw).2
  let r : ℝ := d_min / 3
  have hr_pos : 0 < r := div_pos hd_pos (by norm_num)
  have hd_eq : d_min = 3 * r := by dsimp [r]; ring
  let Ann : Set Y := C ∩ {u | r ≤ dist u y_star ∧ dist u y_star ≤ 2 * r}
  have hAnn_compact : IsCompact Ann := hC.inter_right
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  have hnot_Ann : ∀ᶠ t in atTop, y t ∉ Ann := by
    by_contra hfreq_not
    rw [Filter.not_eventually] at hfreq_not; simp only [not_not] at hfreq_not
    have hneBot : (atTop ⊓ 𝓟 {t | y t ∈ Ann}).NeBot := Filter.frequently_iff_neBot.mp hfreq_not
    let fAnn := atTop ⊓ 𝓟 {t | y t ∈ Ann}
    obtain ⟨w, hw_Ann, hw_clL⟩ := hAnn_compact.exists_mapClusterPt (f := fAnn)
      (Filter.tendsto_principal.mpr (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
    have hw_ne : w ≠ y_star := fun hweq ↦ by
      have h1 := hw_Ann.2.1; rw [hweq, dist_self] at h1; linarith
    have hd_le : d_min ≤ dist w y_star :=
      Finset.inf'_le _ (hF'_fin.mem_toFinset.mpr ⟨hcluster w (hw_clL.mono inf_le_left), hw_ne⟩)
    linarith [hw_Ann.2.2]
  have hstep_r : ∀ᶠ t in atTop, dist (y (t + 1)) (y t) < r :=
    (Metric.tendsto_nhds.mp hstep r hr_pos).mono fun t ht ↦ by simpa [Real.dist_eq] using ht
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hnot_Ann.and hstep_r)
  obtain ⟨t₁, ht₁_ge, ht₁_ball⟩ :=
    Filter.frequently_atTop.mp (hy_star.frequently (Metric.ball_mem_nhds y_star hr_pos)) T₀
  have hstay : ∀ k, dist (y (t₁ + k)) y_star < r := by
    intro k; induction k with
    | zero => exact ht₁_ball
    | succ k ih =>
      have hk_ge : T₀ ≤ t₁ + k := le_trans ht₁_ge (Nat.le_add_right t₁ k)
      have htri : dist (y (t₁ + k + 1)) y_star < 2 * r := by
        linarith [dist_triangle (y (t₁ + k + 1)) (y (t₁ + k)) y_star, (hT₀ (t₁ + k) hk_ge).2]
      by_contra hge_r
      exact (hT₀ (t₁ + k + 1) (le_trans hk_ge (Nat.le_succ _))).1
        ⟨hy (t₁ + k + 1), not_lt.mp hge_r, htri.le⟩
  obtain ⟨t₂, ht₂_ge, ht₂_ball⟩ :=
    Filter.frequently_atTop.mp (hz_cl.frequently (Metric.ball_mem_nhds z hr_pos)) t₁
  have ht₂_lt : dist (y t₂) y_star < r := (Nat.add_sub_of_le ht₂_ge) ▸ hstay (t₂ - t₁)
  have hd_z : d_min ≤ dist z y_star := Finset.inf'_le _ (hF'_fin.mem_toFinset.mpr hz_F')
  linarith [dist_triangle z (y t₂) y_star, dist_comm z (y t₂)]

private lemma exists_mapClusterPt_lift_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {u : ℕ → X} (hu : ∀ t, u t ∈ K) {w : Y}
    (hw : MapClusterPt w atTop (fun t ↦ f (u t))) :
    ∃ x ∈ K, MapClusterPt x atTop u ∧ f x = w := by
  obtain ⟨U, hU_le, hU_tend_w⟩ := mapClusterPt_iff_ultrafilter.mp hw
  obtain ⟨x, hx_K, hU_le_x⟩ := hK.ultrafilter_le_nhds (U.map u)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hu))
  have hx_within : Tendsto u U (𝓝[K] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hU_le_x
      (Filter.Eventually.of_forall hu)
  exact ⟨x, hx_K, mapClusterPt_iff_ultrafilter.mpr ⟨U, hU_le, hU_le_x⟩,
    tendsto_nhds_unique ((hf x hx_K).tendsto.comp hx_within) hU_tend_w⟩

/-- Under a `T`-live schedule starting in `posPriceBidSet M`, market prices and buyer utilities
converge to `(marketPrice b_star, buyerUtility M b_star)` for any trajectory cluster point
`b_star`. -/
theorem tendsto_price_and_buyerUtility_of_mapClusterPt (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ b_star : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hp₀ : ∀ j, 0 < marketPrice b₀ j)
    (hcluster : MapClusterPt b_star atTop (prdTrajectory M A b₀)) :
    Tendsto (fun t ↦ (marketPrice (prdTrajectory M A b₀ t),
        buyerUtility M (prdTrajectory M A b₀ t)))
      atTop (𝓝 (marketPrice b_star, buyerUtility M b_star)) := by
  set b_traj := prdTrajectory M A b₀
  let K : Set (B → G → ℝ) := flooredBidSet M b₀
  have hK_compact : IsCompact K := isCompact_flooredBidSet M b₀
  have hK_pos : K ⊆ posPriceBidSet M := flooredBidSet_subset_posPriceBidSet M hp₀
  let Φ_pu : (B → G → ℝ) → (G → ℝ) × (B → ℝ) := fun b ↦ (marketPrice b, buyerUtility M b)
  have hcont_pu : ContinuousOn Φ_pu K := continuous_marketPrice.continuousOn.prodMk
    (continuousOn_pi.mpr fun i ↦ (continuousOn_buyerUtility_posPrice M i).mono hK_pos)
  have hunif := hK_compact.uniformContinuousOn_of_continuous hcont_pu
  have htraj_K : ∀ t, b_traj t ∈ K := prdTrajectory_mem_flooredBidSet M A hb₀ hp₀
  have hb_star_K := (stableSet_eq_univ_of_mapClusterPt_prdTrajectory M hlive hb₀ hp₀ hcluster).1
  have hy_step :
      Tendsto (fun t ↦ dist (Φ_pu (b_traj (t + 1))) (Φ_pu (b_traj t))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_dist_succ_prdTrajectory M A hb₀) δ hδ_pos]
      with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at ht ⊢
    exact hδ (b_traj (t + 1)) (htraj_K (t + 1)) (b_traj t) (htraj_K t) ht
  have hy_star : MapClusterPt (Φ_pu b_star) atTop (fun t ↦ Φ_pu (b_traj t)) := by
    obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
    have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b_traj hU_tend
      (Filter.Eventually.of_forall htraj_K)
    exact mapClusterPt_iff_ultrafilter.mpr
      ⟨U, hU_le, (hcont_pu b_star hb_star_K).tendsto.comp hwithin⟩
  refine tendsto_of_dist_succ_tendsto_zero_of_finite_clusterPts
    (hK_compact.image_of_continuousOn hcont_pu) (finite_stationary_price_buyerUtility_image M)
    (fun t ↦ ⟨b_traj t, htraj_K t, rfl⟩) hy_step (fun w hw ↦ ?_) hy_star
  obtain ⟨z, hz_K, hz_cl, rfl⟩ :=
    exists_mapClusterPt_lift_of_isCompact hK_compact hcont_pu htraj_K hw
  exact ⟨z, ⟨hK_pos hz_K,
    (stableSet_eq_univ_of_mapClusterPt_prdTrajectory M hlive hb₀ hp₀ hz_cl).2⟩, rfl⟩

/-- Condensation-point exclusion: under any `T`-live activation schedule `A` and any initial
profile `b₀ ∈ effectiveBidProfileSet M` with strictly positive bids on all positively valued
buyer-good pairs, every cluster point of `prdTrajectory M A b₀` is a market equilibrium bid
profile. -/
theorem isMarketEquilibriumBid_of_mapClusterPt_prdTrajectory (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ b_star : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j)
    (hcluster : MapClusterPt b_star atTop (prdTrajectory M A b₀)) :
    IsMarketEquilibriumBid M b_star := by
  set b_traj := prdTrajectory M A b₀
  have hb₀_nn : ∀ i j, 0 ≤ b₀ i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb₀ i).1 j
  have hp₀ := marketPrice_pos_of_pos_on_pos_val M hb₀_nn hb₀_pos
  have htraj_pos : ∀ t i j, 0 < M.val i j → 0 < b_traj t i j := by
    intro t; induction t with
    | zero => exact hb₀_pos
    | succ t ih =>
      exact fun i j hj ↦ (prdStep_pos_iff M (A t)
        (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t) i j).mpr (ih i j hj)
  obtain ⟨hb_star_floor, hstab_star⟩ :=
    stableSet_eq_univ_of_mapClusterPt_prdTrajectory M hlive hb₀ hp₀ hcluster
  have hb_star_pos := flooredBidSet_subset_posPriceBidSet M hp₀ hb_star_floor
  obtain ⟨hb_star_eff, hp_star⟩ := mem_posPriceBidSet_iff.mp hb_star_pos
  have hb_star_bid : b_star ∈ bidProfileSet M := mem_bidProfileSet_iff.mpr fun i ↦
    effectiveBidSet_subset_bidSet M i (mem_effectiveBidProfileSet_iff.mp hb_star_eff i)
  have hb_star_nn : ∀ i j, 0 ≤ b_star i j :=
    fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb_star_eff i).1 j
  by_contra hnot_ME
  obtain ⟨i₀, j₀, hviol⟩ : ∃ i₀ j₀,
      buyerUtility M b_star i₀ / M.budget i₀ < M.val i₀ j₀ / marketPrice b_star j₀ := by
    by_contra hno; push Not at hno
    exact hnot_ME ⟨hb_star_bid, isMarketEquilibrium_of_bangPerBuck
      (fun i j ↦ tradingPostAlloc_nonneg hb_star_nn i j) hp_star
      (fun j ↦ sum_tradingPostAlloc_eq_one_of_pos hb_star_nn (hp_star j))
      (fun i ↦ (sum_tradingPostAlloc_mul_marketPrice hb_star_nn i).trans
        (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb_star_bid i)).2)
      fun i j ↦ by simpa [buyerUtility_def] using hno i j⟩
  have hu_star_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hb_star_eff i₀
  have hval_pos : 0 < M.val i₀ j₀ := (div_pos_iff_of_pos_right (hp_star j₀)).mp
    ((div_pos hu_star_pos (M.budget_pos i₀)).trans hviol)
  have hb_star_zero : b_star i₀ j₀ = 0 := by
    by_contra hne0
    have hpos : 0 < b_star i₀ j₀ := lt_of_le_of_ne (hb_star_nn i₀ j₀) (Ne.symm hne0)
    have heq :=
      bangPerBuck_eq_of_mem_stableSet M hb_star_pos (hstab_star ▸ Finset.mem_univ i₀) hpos
    linarith
  have hgap_cont : ContinuousAt
      (fun pu : (G → ℝ) × (B → ℝ) ↦ M.val i₀ j₀ / pu.1 j₀ - pu.2 i₀ / M.budget i₀)
      (marketPrice b_star, buyerUtility M b_star) := by
    fun_prop (disch := exact (hp_star j₀).ne')
  have hgap_tend := hgap_cont.tendsto.comp
    (tendsto_price_and_buyerUtility_of_mapClusterPt M hlive hb₀ hp₀ hcluster)
  obtain ⟨T₀, hT₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hgap_tend).1 0 (sub_pos.mpr hviol))
  have hstep_ge : ∀ t ≥ T₀, b_traj t i₀ j₀ ≤ b_traj (t + 1) i₀ j₀ := fun t ht ↦ by
    change b_traj t i₀ j₀ ≤ prdStep M (A t) (b_traj t) i₀ j₀
    by_cases hi₀ : i₀ ∈ A t
    · rw [prdStep_apply_mem M hi₀]
      have hbt_eff := prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t
      have hbij_pos := htraj_pos t i₀ j₀ hval_pos
      have hp_t_pos := (flooredBidSet_subset_posPriceBidSet M hp₀
        (prdTrajectory_mem_flooredBidSet M A hb₀ hp₀ t)).2 j₀
      have hu_t_pos := buyerUtility_pos_of_mem_effectiveBidProfileSet M hbt_eff i₀
      have hgt_t := (div_lt_div_iff₀ (M.budget_pos i₀) hp_t_pos).mp (sub_pos.mp (hT₀ t ht))
      dsimp only at hgt_t
      rw [prdPlayerBid_def, tradingPostAlloc_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hbij_pos h), le_div_iff₀ hu_t_pos,
        show M.budget i₀ * (M.val i₀ j₀ * (b_traj t i₀ j₀ / marketPrice (b_traj t) j₀)) =
          (M.budget i₀ * M.val i₀ j₀ / marketPrice (b_traj t) j₀) * b_traj t i₀ j₀ by ring,
        mul_comm (b_traj t i₀ j₀)]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp_t_pos).mpr (by linarith)) hbij_pos.le
    · rw [prdStep_apply_notMem M hi₀]
  have hstay_ge : ∀ k, b_traj T₀ i₀ j₀ ≤ b_traj (T₀ + k) i₀ j₀ := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep_ge (T₀ + k) (Nat.le_add_right T₀ k))
  have hcoord_cont : Continuous fun b : B → G → ℝ ↦ b i₀ j₀ := by fun_prop
  have hcoord_cl : MapClusterPt (b_star i₀ j₀) atTop (fun t ↦ b_traj t i₀ j₀) :=
    hcluster.continuousAt_comp hcoord_cont.continuousAt
  have hc₀_le : b_traj T₀ i₀ j₀ ≤ b_star i₀ j₀ :=
    isClosed_Ici.mem_of_mapClusterPt hcoord_cl (Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦
      (Nat.add_sub_of_le ht) ▸ hstay_ge (t - T₀)⟩)
  linarith [htraj_pos T₀ i₀ j₀ hval_pos]

/-- Potential values along any `T`-live asynchronous PRD trajectory starting from an
interior-supported profile in `effectiveBidProfileSet M` converge to `potentialPhiMax M`. -/
theorem tendsto_potentialPhi_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ potentialPhi M (prdTrajectory M A b₀ t)) atTop (𝓝 (potentialPhiMax M)) := by
  set b_traj := prdTrajectory M A b₀
  obtain ⟨b_star, hb_star_eff, hcluster⟩ :=
    (isCompact_effectiveBidProfileSet M).exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr
        (Filter.Eventually.of_forall (prdTrajectory_mem_effectiveBidProfileSet M A hb₀)))
  have hME := isMarketEquilibriumBid_of_mapClusterPt_prdTrajectory M hlive hb₀ hb₀_pos hcluster
  have hphi_eq :=
    (potentialPhi_eq_potentialPhiMax_iff_isMarketEquilibriumBid M hb_star_eff).mpr hME
  have hphi_cl : MapClusterPt (potentialPhiMax M) atTop (fun t ↦ potentialPhi M (b_traj t)) := by
    rw [← hphi_eq]; exact hcluster.continuousAt_comp (continuous_potentialPhi M).continuousAt
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨t₀, _, ht₀_ball⟩ :=
    Filter.frequently_atTop.mp (hphi_cl.frequently (Metric.ball_mem_nhds _ hε)) 0
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hle_max :=
    potentialPhi_le_potentialPhiMax M (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t)
  have hge_t₀ := monotone_potentialPhi_prdTrajectory M A hb₀ ht
  rw [Real.dist_eq] at ht₀_ball ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ht₀_ball).1], by linarith⟩

private lemma tendsto_zero_of_potentialPhi_prdTrajectory (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j)
    (d : (B → G → ℝ) → ℝ) (hd_nn : ∀ b, 0 ≤ d b)
    (hd_small : ∀ ε > 0, ∃ δ > 0, ∀ b ∈ effectiveBidProfileSet M,
      potentialPhiMax M - δ < potentialPhi M b → d b < ε) :
    Tendsto (fun t ↦ d (prdTrajectory M A b₀ t)) atTop (𝓝 0) := by
  have hphi := tendsto_potentialPhi_prdTrajectory M hlive hb₀ hb₀_pos
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hd_small ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hphi δ hδ_pos
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hclose := Real.dist_eq _ _ ▸ hT₀ t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn _)]
  exact hδ (prdTrajectory M A b₀ t) (prdTrajectory_mem_effectiveBidProfileSet M A hb₀ t)
    (by linarith [(abs_lt.mp hclose).1])

/-- Bid convergence to the equilibrium set: under any `T`-live schedule `A`, the distance
`Metric.infDist` from `prdTrajectory M A b₀ t` to the market equilibrium bid profile set converges
to `0` as `t → ∞`. -/
theorem tendsto_infDist_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (prdTrajectory M A b₀ t)
        {b_star | IsMarketEquilibriumBid M b_star})
      atTop (𝓝 0) :=
  tendsto_zero_of_potentialPhi_prdTrajectory M hlive hb₀ hb₀_pos
    (fun b ↦ Metric.infDist b {b_star | IsMarketEquilibriumBid M b_star})
    (fun _ ↦ Metric.infDist_nonneg) (fun _ hε ↦ infDist_lt_of_potentialPhi_gt M hε)

/-- Euclidean (`ℓ_2`) bid convergence to the equilibrium set: under any `T`-live schedule `A`, the
Euclidean `Metric.infDist` of `toEuclideanProfile (prdTrajectory M A b₀ t)` to the Euclidean
market equilibrium bid profile set converges to `0` as `t → ∞`. -/
theorem tendsto_euclidean_infDist_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (toEuclideanProfile (prdTrajectory M A b₀ t))
        (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star}))
      atTop (𝓝 0) :=
  tendsto_zero_of_potentialPhi_prdTrajectory M hlive hb₀ hb₀_pos
    (fun b ↦ Metric.infDist (toEuclideanProfile b)
      (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star}))
    (fun _ ↦ Metric.infDist_nonneg) (fun _ hε ↦ euclidean_infDist_lt_of_potentialPhi_gt M hε)

/-- Price convergence: under any `T`-live schedule `A`, the market prices
`marketPrice (prdTrajectory M A b₀ t)` converge to the unique equilibrium price vector
`equilibriumPrice M`. -/
theorem tendsto_marketPrice_prdTrajectory (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ marketPrice (prdTrajectory M A b₀ t)) atTop (𝓝 (equilibriumPrice M)) := by
  have hb₀_nn : ∀ i j, 0 ≤ b₀ i j := fun i j ↦ (mem_effectiveBidProfileSet_iff.mp hb₀ i).1 j
  have hp₀ := marketPrice_pos_of_pos_on_pos_val M hb₀_nn hb₀_pos
  obtain ⟨b_star, _, hcluster⟩ :=
    (isCompact_effectiveBidProfileSet M).exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr
        (Filter.Eventually.of_forall (prdTrajectory_mem_effectiveBidProfileSet M A hb₀)))
  have hpu := tendsto_price_and_buyerUtility_of_mapClusterPt M hlive hb₀ hp₀ hcluster
  have hp_eq := (isMarketEquilibriumBid_of_mapClusterPt_prdTrajectory M hlive hb₀ hb₀_pos
    hcluster).marketPrice_eq_equilibriumPrice
  exact hp_eq ▸ continuous_fst.continuousAt.tendsto.comp hpu

/-- Positive-valuation specialization of `tendsto_infDist_prdTrajectory` on `bidProfileSet M`. -/
theorem tendsto_infDist_prdTrajectory_of_pos_val (M : LinearFisherMarket B G) [DecidableEq B]
    (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A)
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (prdTrajectory M A b₀ t)
        {b_star | IsMarketEquilibriumBid M b_star}) atTop (𝓝 0) :=
  tendsto_infDist_prdTrajectory M hlive
    (mem_effectiveBidProfileSet_iff.mpr fun i ↦
      (effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸ mem_bidProfileSet_iff.mp hb₀ i)
    fun i j _ ↦ hb₀_pos i j

/-- Positive-valuation specialization of `tendsto_euclidean_infDist_prdTrajectory` on
`bidProfileSet M`. -/
theorem tendsto_euclidean_infDist_prdTrajectory_of_pos_val (M : LinearFisherMarket B G)
    [DecidableEq B] (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {A : ℕ → Finset B}
    (hlive : IsTLive T A) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (toEuclideanProfile (prdTrajectory M A b₀ t))
        (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star})) atTop (𝓝 0) :=
  tendsto_euclidean_infDist_prdTrajectory M hlive
    (mem_effectiveBidProfileSet_iff.mpr fun i ↦
      (effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸ mem_bidProfileSet_iff.mp hb₀ i)
    fun i j _ ↦ hb₀_pos i j

/-- Positive-valuation specialization of `tendsto_marketPrice_prdTrajectory` on
`bidProfileSet M`. -/
theorem tendsto_marketPrice_prdTrajectory_of_pos_val (M : LinearFisherMarket B G) [DecidableEq B]
    (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A)
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < b₀ i j) :
    Tendsto (fun t ↦ marketPrice (prdTrajectory M A b₀ t)) atTop (𝓝 (equilibriumPrice M)) :=
  tendsto_marketPrice_prdTrajectory M hlive
    (mem_effectiveBidProfileSet_iff.mpr fun i ↦
      (effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸ mem_bidProfileSet_iff.mp hb₀ i)
    fun i j _ ↦ hb₀_pos i j

end AsynchronousConvergence

end Papers.arxiv_2307_04108
