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

public import Papers.arxiv_2307_04108.AssociatedGame
public import Papers.arxiv_2307_04108.SubsetUpdates

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Best-Response Water-Filling Structure and Equilibrium-Potential Equivalence

This module completes the formalization of Section 2, Section 3, and Appendix A of Kolumbus, Levy,
and Nisan (`arXiv:2307.04108v1`) under standard Lean axioms:

- **Single-valued water-filling best responses**: unique best response
  `assocBestResponse` and bang-per-buck threshold `bestResponseThreshold` ($c^*$), exact support
  and water-filling formulas, sharp upper bounds on $c^*$, and coincidence of best responses in
  $\tilde{G}$ and $G'$.
- **Equilibrium-potential equivalence**: identity of pure
  Nash equilibria of $\tilde{G}$, market equilibrium bid profiles of the Fisher market, and global
  maximizers of `potentialPhi` on `effectiveBidProfileSet` (and on `bidProfileSet` when all
  valuations are strictly positive), via the intermediate equivalence with $G'$.
- **Fundamental Fisher-market equilibrium properties**:
  existence and compactness of market equilibria, uniqueness of equilibrium prices
  (`equilibriumPrice`) and buyer utilities, convexity of equilibrium bid profiles and allocations,
  and Nash social welfare maximization (`IsMarketEquilibrium.nashSocialWelfare_le`).

## Source correspondence

- `\label{lemma:br_uu_uy}`: `assocBestResponse`, `bestResponseThreshold`,
  `existsUnique_isMaxOn_associatedUtility`, `assocBestResponse_support_eq`,
  `assocBestResponse_bangPerBuck_le`, `assocBestResponse_bangPerBuck_eq`,
  `assocBestResponse_apply_eq_max`, `eq_bestResponseThreshold_of_eq_max`,
  `bestResponseThreshold_pos`, `bestResponseThreshold_le_inv_budget`,
  `bestResponseThreshold_lt_card_div_budget`, `isMaxOn_logPriceUtility_iff_eq_assocBestResponse`.
- `\label{thm:equlibrium-and-potential}`, `\label{def:ME}`:
  `isMarketEquilibriumBid_iff_forall_isMaxOn_logPriceUtility`,
  `isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid`,
  `isMarketEquilibriumBid_iff_isMaxOn_potentialPhi`,
  `setOf_isNashEquilibriumOn_eq_isMarketEquilibriumBid`,
  `setOf_isMarketEquilibriumBid_eq_isMaxOn_potentialPhi`,
  `setOf_isNashEquilibriumOn_bidSet_eq_isMarketEquilibriumBid`,
  `setOf_isMarketEquilibriumBid_eq_isMaxOn_bidProfileSet_potentialPhi`,
  `exists_isMarketEquilibriumBid`, `exists_isMarketEquilibrium`,
  `potentialPhiMax`, `equilibriumPrice`, `IsMarketEquilibriumBid.marketPrice_eq`,
  `IsMarketEquilibriumBid.buyerUtility_eq`, `IsMarketEquilibrium.price_eq`,
  `IsMarketEquilibrium.bundleUtility_eq`, `convex_setOf_isMarketEquilibriumBid`,
  `convex_setOf_isMarketEquilibrium`, `IsMarketEquilibrium.nashSocialWelfare_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset

/-! ### 1. Single-Valued Best Response and Water-Filling Threshold -/

section BestResponseStructure

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Pre-price parameterized objective matching `associatedUtility M (Function.update b i b_i) i`
when `θ = prePrice i b`. -/
private noncomputable def prePriceAssocObj (M : LinearFisherMarket B G) (i : B)
    (θ b_i : G → ℝ) : ℝ :=
  (∑ j, b_i j * Real.log (M.val i j)) +
    ∑ j, ((θ j + b_i j) + Real.negMulLog (θ j + b_i j))

private lemma associatedUtility_update_eq_prePriceAssocObj (M : LinearFisherMarket B G)
    [DecidableEq B] (b : B → G → ℝ) (i : B) (b_i : G → ℝ) :
    associatedUtility M (Function.update b i b_i) i = prePriceAssocObj M i (prePrice i b) b_i := by
  simp only [associatedUtility_def, prePriceAssocObj, Function.update_self, marketPrice_update]

private lemma strictConcaveOn_prePriceAssocObj (M : LinearFisherMarket B G) (i : B) {θ : G → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) :
    StrictConcaveOn ℝ (effectiveBidSet M i) (prePriceAssocObj M i θ) := by
  refine ⟨convex_effectiveBidSet M i, fun x hx y hy hxy a c ha hc hac ↦ ?_⟩
  have hx_nn := (mem_effectiveBidSet_iff.mp hx).1
  have hy_nn := (mem_effectiveBidSet_iff.mp hy).1
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  simp only [prePriceAssocObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin1 :
      a * (∑ j, x j * Real.log (M.val i j)) + c * (∑ j, y j * Real.log (M.val i j)) =
        ∑ j, (a * x j + c * y j) * Real.log (M.val i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin2 : ∀ j, a * (θ j + x j) + c * (θ j + y j) = θ j + (a * x j + c * y j) := fun j ↦ by
    linear_combination θ j * hac
  have hle : ∀ j ∈ Finset.univ,
      a * ((θ j + x j) + Real.negMulLog (θ j + x j)) +
          c * ((θ j + y j) + Real.negMulLog (θ j + y j)) ≤
        (θ j + (a * x j + c * y j)) + Real.negMulLog (θ j + (a * x j + c * y j)) := fun j _ ↦ by
    have hconc := Real.concaveOn_negMulLog.2 (add_nonneg (hθ j) (hx_nn j))
      (add_nonneg (hθ j) (hy_nn j)) ha.le hc.le hac
    simp only [smul_eq_mul, hlin2 j] at hconc
    linarith [hlin2 j]
  have hlt :
      a * ((θ j₀ + x j₀) + Real.negMulLog (θ j₀ + x j₀)) +
          c * ((θ j₀ + y j₀) + Real.negMulLog (θ j₀ + y j₀)) <
        (θ j₀ + (a * x j₀ + c * y j₀)) + Real.negMulLog (θ j₀ + (a * x j₀ + c * y j₀)) := by
    have hsconc := Real.strictConcaveOn_negMulLog.2 (add_nonneg (hθ j₀) (hx_nn j₀))
      (add_nonneg (hθ j₀) (hy_nn j₀)) (fun heq ↦ hj₀ (add_left_cancel heq)) ha hc hac
    simp only [smul_eq_mul, hlin2 j₀] at hsconc
    linarith [hlin2 j₀]
  have hsum_lt := Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith [hlin1]

private lemma existsUnique_isMaxOn_prePriceAssocObj (M : LinearFisherMarket B G) (i : B)
    {θ : G → ℝ} (hθ : ∀ j, 0 ≤ θ j) :
    ∃! b_star, b_star ∈ effectiveBidSet M i ∧
      IsMaxOn (prePriceAssocObj M i θ) (effectiveBidSet M i) b_star := by
  have hcont : Continuous (prePriceAssocObj M i θ) := by
    unfold prePriceAssocObj; fun_prop
  obtain ⟨b_star, hbs, hmax⟩ :=
    (isCompact_effectiveBidSet M i).exists_isMaxOn (effectiveBidSet_nonempty M i)
      hcont.continuousOn
  refine ⟨b_star, ⟨hbs, hmax⟩, fun y ⟨hy, hymax⟩ ↦ ?_⟩
  by_contra hne
  have hmid_mem : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • b_star ∈ effectiveBidSet M i :=
    convex_effectiveBidSet M i hy hbs (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConcaveOn_prePriceAssocObj M i hθ).2 hy hbs hne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hle1 : prePriceAssocObj M i θ ((2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • b_star) ≤
      prePriceAssocObj M i θ b_star := isMaxOn_iff.mp hmax _ hmid_mem
  have hle2 : prePriceAssocObj M i θ b_star ≤ prePriceAssocObj M i θ y :=
    isMaxOn_iff.mp hymax b_star hbs
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Player `i`'s unique best response in the associated game $\tilde{G}$ to `b_{-i}`, defined
solely as a function of `prePrice i b` (and defaulting to `j ↦ B_i * a_{ij}` outside nonnegative
pre-prices). -/
noncomputable def assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : G → ℝ :=
  if hθ : ∀ j, 0 ≤ prePrice i b j then
    (existsUnique_isMaxOn_prePriceAssocObj M i hθ).choose
  else
    fun j ↦ M.budget i * M.val i j

/-- `assocBestResponse M i b` depends only on `prePrice i b`. -/
theorem assocBestResponse_congr_prePrice (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    {b₁ b₂ : B → G → ℝ} (hpre : prePrice i b₁ = prePrice i b₂) :
    assocBestResponse M i b₁ = assocBestResponse M i b₂ := by
  simp only [assocBestResponse, hpre]

/-- Updating player `i`'s own bid leaves `assocBestResponse M i` unchanged. -/
@[simp]
theorem assocBestResponse_update_self (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (b'_i : G → ℝ) :
    assocBestResponse M i (Function.update b i b'_i) = assocBestResponse M i b :=
  assocBestResponse_congr_prePrice M i (funext (prePrice_update_self i b b'_i))

/-- `assocBestResponse M i b` always belongs to `effectiveBidSet M i`. -/
theorem assocBestResponse_mem_effectiveBidSet (M : LinearFisherMarket B G) [DecidableEq B]
    (i : B) (b : B → G → ℝ) :
    assocBestResponse M i b ∈ effectiveBidSet M i := by
  dsimp [assocBestResponse]
  split_ifs with hθ
  · exact (existsUnique_isMaxOn_prePriceAssocObj M i hθ).choose_spec.1.1
  · exact budget_mul_val_mem_effectiveBidSet M i

/-- Under nonnegative pre-prices, `assocBestResponse M i b` maximizes `associatedUtility` on
`effectiveBidSet M i`. -/
theorem isMaxOn_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
      (effectiveBidSet M i) (assocBestResponse M i b) := by
  have heq : (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) =
      prePriceAssocObj M i (prePrice i b) :=
    funext (associatedUtility_update_eq_prePriceAssocObj M b i)
  rw [heq]
  dsimp [assocBestResponse]
  split_ifs
  exact (existsUnique_isMaxOn_prePriceAssocObj M i hθ).choose_spec.1.2

/-- `assocBestResponse M i b` is a constrained best response for player `i` in the associated
game on `effectiveBidSet M`. -/
theorem isBestResponseOn_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    GameTheory.IsBestResponseOn (effectiveBidSet M) (associatedGamePayoff M) i b
      (assocBestResponse M i b) :=
  ⟨assocBestResponse_mem_effectiveBidSet M i b,
    fun z hz ↦ isMaxOn_iff.mp (isMaxOn_assocBestResponse M hθ) z hz⟩

/-- Unique characterization of maximizers of `associatedUtility` on `effectiveBidSet M i`. -/
theorem isMaxOn_associatedUtility_iff_eq_assocBestResponse (M : LinearFisherMarket B G)
    [DecidableEq B] {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {b_star : G → ℝ} :
    (b_star ∈ effectiveBidSet M i ∧
        IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
          (effectiveBidSet M i) b_star) ↔
      b_star = assocBestResponse M i b := by
  constructor
  · rintro ⟨hbs, hmax⟩
    have heq : (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) =
        prePriceAssocObj M i (prePrice i b) :=
      funext (associatedUtility_update_eq_prePriceAssocObj M b i)
    rw [heq] at hmax
    dsimp [assocBestResponse]
    split_ifs
    exact (existsUnique_isMaxOn_prePriceAssocObj M i hθ).choose_spec.2 b_star ⟨hbs, hmax⟩
  · rintro rfl
    exact ⟨assocBestResponse_mem_effectiveBidSet M i b, isMaxOn_assocBestResponse M hθ⟩

/-- Existence and uniqueness of player `i`'s best response on `effectiveBidSet M i`. -/
theorem existsUnique_isMaxOn_associatedUtility (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    ∃! b_star, b_star ∈ effectiveBidSet M i ∧
      IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
        (effectiveBidSet M i) b_star := by
  refine ⟨assocBestResponse M i b,
    (isMaxOn_associatedUtility_iff_eq_assocBestResponse M hθ).mpr rfl, fun y hy ↦ ?_⟩
  exact (isMaxOn_associatedUtility_iff_eq_assocBestResponse M hθ).mp hy

/-- At `assocBestResponse M i b`, every positively valued good has strictly positive resulting
price. -/
theorem pos_price_assocBestResponse (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {j : G} (haj : 0 < M.val i j) :
    0 < prePrice i b j + assocBestResponse M i b j :=
  pos_price_of_isMaxOn_associatedUtility M hθ (assocBestResponse_mem_effectiveBidSet M i b)
    (isMaxOn_assocBestResponse M hθ) haj

/-- Best-response bang-per-buck threshold $c^*$ for buyer $i$ against `b_{-i}`:
`exp ((∑ j, log(a_{ij} / (θ_{ij} + b^*_{ij})) * b^*_{ij}) / B_i)`. -/
noncomputable def bestResponseThreshold (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) : ℝ :=
  Real.exp ((∑ j, Real.log (M.val i j / (prePrice i b j + assocBestResponse M i b j)) *
    assocBestResponse M i b j) / M.budget i)

theorem bestResponseThreshold_def (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) :
    bestResponseThreshold M i b =
      Real.exp ((∑ j, Real.log (M.val i j / (prePrice i b j + assocBestResponse M i b j)) *
        assocBestResponse M i b j) / M.budget i) := by rfl

/-- `bestResponseThreshold M i b` depends only on `prePrice i b`. -/
theorem bestResponseThreshold_congr_prePrice (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    {b₁ b₂ : B → G → ℝ} (hpre : prePrice i b₁ = prePrice i b₂) :
    bestResponseThreshold M i b₁ = bestResponseThreshold M i b₂ := by
  simp only [bestResponseThreshold, hpre, assocBestResponse_congr_prePrice M i hpre]

/-- Updating player `i`'s own bid leaves `bestResponseThreshold M i` unchanged. -/
@[simp]
theorem bestResponseThreshold_update_self (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) (b'_i : G → ℝ) :
    bestResponseThreshold M i (Function.update b i b'_i) = bestResponseThreshold M i b := by
  simp only [bestResponseThreshold, prePrice_update_self, assocBestResponse_update_self]

/-- Strict positivity of `bestResponseThreshold M i b`. -/
theorem bestResponseThreshold_pos (M : LinearFisherMarket B G) [DecidableEq B] (i : B)
    (b : B → G → ℝ) :
    0 < bestResponseThreshold M i b :=
  Real.exp_pos _

/-- Bang-per-buck upper bound at `assocBestResponse`: for every good `j`,
`a_{ij} / (θ_{ij} + b^*_{ij}) ≤ c^*`. -/
theorem assocBestResponse_bangPerBuck_le (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (j : G) :
    M.val i j / (prePrice i b j + assocBestResponse M i b j) ≤ bestResponseThreshold M i b := by
  rcases eq_or_lt_of_le (M.val_nonneg i j) with haj0 | haj
  · simp [← haj0, (bestResponseThreshold_pos M i b).le]
  · have hbs := assocBestResponse_mem_effectiveBidSet M i b
    obtain ⟨hp_star, hlin⟩ := (isMaxOn_associatedUtility_iff M hθ hbs).mp
      (isMaxOn_assocBestResponse M hθ)
    have hw := (effectiveBidSet_weights_le_and_eq M hbs hlin).1 j haj
    have hq_pos : 0 < M.val i j / (prePrice i b j + assocBestResponse M i b j) :=
      div_pos haj (hp_star j haj)
    rw [bestResponseThreshold, ← Real.exp_log hq_pos]
    exact Real.exp_le_exp.mpr hw

/-- Bang-per-buck equalization on the support of `assocBestResponse`: whenever `0 < b^*_{ij}`,
`a_{ij} / (θ_{ij} + b^*_{ij}) = c^*`. -/
theorem assocBestResponse_bangPerBuck_eq (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {j : G}
    (hbj : 0 < assocBestResponse M i b j) :
    M.val i j / (prePrice i b j + assocBestResponse M i b j) = bestResponseThreshold M i b := by
  have hbs := assocBestResponse_mem_effectiveBidSet M i b
  have haj : 0 < M.val i j := by
    rcases eq_or_lt_of_le (M.val_nonneg i j) with h0 | hpos
    · linarith [(mem_effectiveBidSet_iff.mp hbs).2.2 j h0.symm]
    · exact hpos
  obtain ⟨hp_star, hlin⟩ := (isMaxOn_associatedUtility_iff M hθ hbs).mp
    (isMaxOn_assocBestResponse M hθ)
  have hw := (effectiveBidSet_weights_le_and_eq M hbs hlin).2 j hbj
  have hq_pos : 0 < M.val i j / (prePrice i b j + assocBestResponse M i b j) :=
    div_pos haj (hp_star j haj)
  rw [bestResponseThreshold, ← hw, Real.exp_log hq_pos]

/-- Support characterization of `assocBestResponse`:
`{j | 0 < b^*_{ij}} = {j | c^* * θ_{ij} < a_{ij}}`. -/
theorem assocBestResponse_support_eq (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    {j : G | 0 < assocBestResponse M i b j} =
      {j : G | bestResponseThreshold M i b * prePrice i b j < M.val i j} := by
  ext j
  simp only [Set.mem_ofPred_eq]
  have hc_pos := bestResponseThreshold_pos M i b
  constructor
  · intro hbj
    have hp_pos : 0 < prePrice i b j + assocBestResponse M i b j :=
      add_pos_of_nonneg_of_pos (hθ j) hbj
    have heq := (div_eq_iff hp_pos.ne').mp (assocBestResponse_bangPerBuck_eq M hθ hbj)
    nlinarith
  · intro hlt
    have haj : 0 < M.val i j := lt_of_le_of_lt (mul_nonneg hc_pos.le (hθ j)) hlt
    by_contra hle0
    have hbj0 : assocBestResponse M i b j = 0 :=
      le_antisymm (not_lt.mp hle0) ((mem_effectiveBidSet_iff.mp
        (assocBestResponse_mem_effectiveBidSet M i b)).1 j)
    have hp_pos := pos_price_assocBestResponse M hθ haj
    rw [hbj0, add_zero] at hp_pos
    have hbang := assocBestResponse_bangPerBuck_le M hθ j
    rw [hbj0, add_zero, div_le_iff₀ hp_pos] at hbang
    linarith

/-- Explicit water-filling formula for best-response bids:
`b^*_{ij} = max (a_{ij} / c^* - θ_{ij}) 0`. -/
theorem assocBestResponse_apply_eq_max (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) (j : G) :
    assocBestResponse M i b j =
      max (M.val i j / bestResponseThreshold M i b - prePrice i b j) 0 := by
  have hc_pos := bestResponseThreshold_pos M i b
  by_cases hbj : 0 < assocBestResponse M i b j
  · have hp_pos : 0 < prePrice i b j + assocBestResponse M i b j :=
      add_pos_of_nonneg_of_pos (hθ j) hbj
    have heq := (div_eq_iff hp_pos.ne').mp (assocBestResponse_bangPerBuck_eq M hθ hbj)
    have hsol : assocBestResponse M i b j =
        M.val i j / bestResponseThreshold M i b - prePrice i b j := by
      field_simp [hc_pos.ne']
      linarith
    rw [← hsol, max_eq_left hbj.le]
  · have hbj0 : assocBestResponse M i b j = 0 :=
      le_antisymm (not_lt.mp hbj) ((mem_effectiveBidSet_iff.mp
        (assocBestResponse_mem_effectiveBidSet M i b)).1 j)
    have hnot_supp : ¬ (bestResponseThreshold M i b * prePrice i b j < M.val i j) := by
      intro hlt
      have : j ∈ {k : G | 0 < assocBestResponse M i b k} := by
        rw [assocBestResponse_support_eq M hθ]; exact hlt
      exact hbj this
    have hle : M.val i j / bestResponseThreshold M i b - prePrice i b j ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hc_pos]
      linarith [not_lt.mp hnot_supp]
    rw [hbj0, max_eq_right hle]

/-- Uniqueness of the threshold constant `c > 0` in the water-filling representation
`b^*_{ij} = max (a_{ij} / c - θ_{ij}) 0`. -/
theorem eq_bestResponseThreshold_of_eq_max (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {c : ℝ} (hc : 0 < c)
    (hmax_eq : ∀ j, assocBestResponse M i b j = max (M.val i j / c - prePrice i b j) 0) :
    c = bestResponseThreshold M i b := by
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  have hex : ∃ j, 0 < assocBestResponse M i b j := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j, assocBestResponse M i b j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hbs.1 j)
    linarith [hbs.2.1, M.budget_pos i]
  obtain ⟨j, hj⟩ := hex
  have haj : 0 < M.val i j := by
    rcases eq_or_lt_of_le (M.val_nonneg i j) with h0 | hpos
    · linarith [hbs.2.2 j h0.symm]
    · exact hpos
  have h1 : assocBestResponse M i b j = M.val i j / c - prePrice i b j := by
    have h := hmax_eq j
    rcases le_total 0 (M.val i j / c - prePrice i b j) with hge | hle
    · rwa [max_eq_left hge] at h
    · rw [max_eq_right hle] at h; linarith
  have h2 : assocBestResponse M i b j =
      M.val i j / bestResponseThreshold M i b - prePrice i b j := by
    have h := assocBestResponse_apply_eq_max M hθ j
    have hge : 0 ≤ M.val i j / bestResponseThreshold M i b - prePrice i b j := by
      by_contra hlt
      rw [max_eq_right (not_le.mp hlt).le] at h
      linarith
    rwa [max_eq_left hge] at h
  have hdiv_eq : M.val i j / c = M.val i j / bestResponseThreshold M i b := by linarith
  have hc_pos := bestResponseThreshold_pos M i b
  field_simp [hc.ne', hc_pos.ne'] at hdiv_eq
  nlinarith

/-- Sharp unconditional upper bound `bestResponseThreshold M i b ≤ 1 / M.budget i`. -/
theorem bestResponseThreshold_le_inv_budget (M : LinearFisherMarket B G) [DecidableEq B] {i : B}
    {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    bestResponseThreshold M i b ≤ 1 / M.budget i := by
  have hc_pos := bestResponseThreshold_pos M i b
  have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
  have hterm : ∀ j, bestResponseThreshold M i b * assocBestResponse M i b j ≤ M.val i j := by
    intro j
    rcases eq_or_lt_of_le (hbs.1 j) with h0 | hpos
    · simp [← h0, M.val_nonneg i j]
    · have hp_pos : 0 < prePrice i b j + assocBestResponse M i b j :=
        add_pos_of_nonneg_of_pos (hθ j) hpos
      have heq := (div_eq_iff hp_pos.ne').mp (assocBestResponse_bangPerBuck_eq M hθ hpos)
      nlinarith [hθ j]
  have hsum : bestResponseThreshold M i b * M.budget i ≤ 1 := by
    calc
      bestResponseThreshold M i b * M.budget i
        = ∑ j, bestResponseThreshold M i b * assocBestResponse M i b j := by
          rw [← Finset.mul_sum, hbs.2.1]
      _ ≤ ∑ j, M.val i j := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 1 := M.val_sum_eq_one i
  exact (le_div_iff₀ (M.budget_pos i)).mpr hsum

/-- Strict upper bound `bestResponseThreshold M i b < card G / M.budget i` whenever the other
players' bids lie in `bidSet` and the market has at least two buyers or at least two goods
(`2 ≤ card B ∨ 2 ≤ card G`). -/
theorem bestResponseThreshold_lt_card_div_budget (M : LinearFisherMarket B G) [DecidableEq B]
    {i : B} {b : B → G → ℝ} (hb_other : ∀ k, k ≠ i → b k ∈ bidSet M k)
    (hcard : 2 ≤ Fintype.card B ∨ 2 ≤ Fintype.card G) :
    bestResponseThreshold M i b < (Fintype.card G : ℝ) / M.budget i := by
  have hθ : ∀ j, 0 ≤ prePrice i b j := fun j ↦
    Finset.sum_nonneg fun k hk ↦ (mem_bidSet_iff.mp (hb_other k (Finset.ne_of_mem_erase hk))).1 j
  have hle_inv := bestResponseThreshold_le_inv_budget M hθ
  by_cases hG2 : 2 ≤ Fintype.card G
  · have h1lt : (1 : ℝ) < Fintype.card G := by exact_mod_cast hG2
    exact hle_inv.trans_lt (div_lt_div_of_pos_right h1lt (M.budget_pos i))
  · have hB2 : 2 ≤ Fintype.card B := hcard.resolve_right hG2
    have hne_G : Nonempty G := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : ∑ j : G, M.val i j = 0 := Finset.sum_eq_zero fun j _ ↦ hempty.elim j
      linarith [M.val_sum_eq_one i]
    have hcardG1 : Fintype.card G = 1 := by
      have hpos : 0 < Fintype.card G := Fintype.card_pos
      omega
    obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card hB2 i
    have hbk := mem_bidSet_iff.mp (hb_other k hki)
    have hex_j : ∃ j, 0 < b k j := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j, b k j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (hbk.1 j)
      linarith [hbk.2, M.budget_pos k]
    obtain ⟨j₀, hj₀⟩ := hex_j
    have huniq : ∀ j : G, j = j₀ := fun j ↦
      Fintype.card_le_one_iff.mp hcardG1.le j j₀
    have hbs := mem_effectiveBidSet_iff.mp (assocBestResponse_mem_effectiveBidSet M i b)
    have hbs_j₀ : assocBestResponse M i b j₀ = M.budget i := by
      have hsum : ∑ j, assocBestResponse M i b j = assocBestResponse M i b j₀ :=
        Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      linarith [hbs.2.1]
    have hθ_pos : 0 < prePrice i b j₀ := by
      rw [prePrice_def]
      exact hj₀.trans_le (Finset.single_le_sum
        (fun l hl ↦ (mem_bidSet_iff.mp (hb_other l (Finset.ne_of_mem_erase hl))).1 j₀)
        (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
    have hval_j₀ : M.val i j₀ = 1 := by
      have hsum : ∑ j, M.val i j = M.val i j₀ :=
        Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      linarith [M.val_sum_eq_one i]
    have hc_pos := bestResponseThreshold_pos M i b
    have hp_pos : 0 < prePrice i b j₀ + assocBestResponse M i b j₀ := by
      linarith [M.budget_pos i, hbs_j₀]
    have heq := (div_eq_iff hp_pos.ne').mp
      (assocBestResponse_bangPerBuck_eq M hθ (hbs_j₀ ▸ M.budget_pos i))
    rw [hval_j₀, hbs_j₀] at heq
    have hlt_one : bestResponseThreshold M i b * M.budget i < 1 := by nlinarith
    rw [hcardG1, Nat.cast_one]
    exact (lt_div_iff₀ (M.budget_pos i)).mpr hlt_one

/-- Best-response bids for `logPriceUtility` ($u'_i$) on positive-price bids in
`effectiveBidSet M i` coincide with `assocBestResponse M i b` and are unique. -/
theorem isMaxOn_logPriceUtility_iff_eq_assocBestResponse (M : LinearFisherMarket B G)
    [DecidableEq B] {i : B} {b : B → G → ℝ} (hθ : ∀ j, 0 ≤ prePrice i b j) {b_star : G → ℝ} :
    (b_star ∈ {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j} ∧
        IsMaxOn (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i)
          {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j}
          b_star) ↔
      b_star = assocBestResponse M i b := by
  let D := {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j}
  have habr_D : assocBestResponse M i b ∈ D :=
    ⟨assocBestResponse_mem_effectiveBidSet M i b, fun j hj ↦ pos_price_assocBestResponse M hθ hj⟩
  have habr_max : IsMaxOn (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i) D
      (assocBestResponse M i b) := by
    rw [isMaxOn_logPriceUtility_iff M hθ habr_D.1 habr_D.2]
    intro b'_i hb'
    have hbs := mem_effectiveBidSet_iff.mp habr_D.1
    have hb's := mem_effectiveBidSet_iff.mp hb'
    calc
      ∑ j, (M.val i j / (prePrice i b j + assocBestResponse M i b j)) * b'_i j
        ≤ ∑ j, bestResponseThreshold M i b * b'_i j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (assocBestResponse_bangPerBuck_le M hθ j) (hb's.1 j)
      _ = bestResponseThreshold M i b * M.budget i := by rw [← Finset.mul_sum, hb's.2.1]
      _ = ∑ j, bestResponseThreshold M i b * assocBestResponse M i b j := by
          rw [← Finset.mul_sum, hbs.2.1]
      _ = ∑ j, (M.val i j / (prePrice i b j + assocBestResponse M i b j)) *
            assocBestResponse M i b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases eq_or_lt_of_le (hbs.1 j) with h0 | hpos
          · simp [← h0]
          · rw [assocBestResponse_bangPerBuck_eq M hθ hpos]
  constructor
  · rintro ⟨hbs_D, hmax⟩
    by_contra hne
    have hmid_D : (2⁻¹ : ℝ) • b_star + (2⁻¹ : ℝ) • assocBestResponse M i b ∈ D :=
      (strictConcaveOn_logPriceUtility_effectiveBidSet M b i).1 hbs_D habr_D
        (by norm_num) (by norm_num) (by norm_num)
    have hstrict := (strictConcaveOn_logPriceUtility_effectiveBidSet M b i).2 hbs_D habr_D hne
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    have hle1 := isMaxOn_iff.mp habr_max _ hmid_D
    have hle2 := isMaxOn_iff.mp hmax _ habr_D
    simp only [smul_eq_mul] at hstrict
    linarith
  · rintro rfl
    exact ⟨habr_D, habr_max⟩

end BestResponseStructure

/-! ### 2. Equilibrium-Potential Equivalence and Market Equilibrium Properties -/

section EquilibriumAndPotential

variable {B G : Type*} [Fintype B] [Fintype G]

/-- A bid profile `b` is a market equilibrium bid profile if and only if
`b ∈ effectiveBidProfileSet M`, every good has positive market price, and every buyer `i` maximizes
`logPriceUtility` ($u'_i$) on positive-price bids in `effectiveBidSet M i`. -/
theorem isMarketEquilibriumBid_iff_forall_isMaxOn_logPriceUtility (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} :
    IsMarketEquilibriumBid M b ↔
      b ∈ effectiveBidProfileSet M ∧ (∀ j, 0 < marketPrice b j) ∧
        ∀ i, IsMaxOn (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i)
          {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j} (b i) := by
  constructor
  · intro hME
    obtain ⟨heff, hp_pos⟩ := hME.mem_effectiveBidProfileSet
    obtain ⟨_, _, _, hbang, hsupp⟩ := hME.2.pos_price_and_bangPerBuck
    refine ⟨heff, hp_pos, fun i ↦ ?_⟩
    have hbi : b i ∈ effectiveBidSet M i := mem_effectiveBidProfileSet_iff.mp heff i
    have hθ : ∀ j, 0 ≤ prePrice i b j := fun j ↦
      Finset.sum_nonneg fun k _ ↦ (mem_effectiveBidSet_iff.mp
        (mem_effectiveBidProfileSet_iff.mp heff k)).1 j
    have hp_i : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b i j := fun j _ ↦ by
      rw [prePrice_add_bid]; exact hp_pos j
    rw [isMaxOn_logPriceUtility_iff M hθ hbi hp_i]
    intro b'_i hb'
    have hbi_s := mem_effectiveBidSet_iff.mp hbi
    have hb'_s := mem_effectiveBidSet_iff.mp hb'
    simp_rw [prePrice_add_bid]
    calc
      ∑ j, (M.val i j / marketPrice b j) * b'_i j
        ≤ ∑ j, (buyerUtility M b i / M.budget i) * b'_i j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbang i j) (hb'_s.1 j)
      _ = (buyerUtility M b i / M.budget i) * M.budget i := by rw [← Finset.mul_sum, hb'_s.2.1]
      _ = ∑ j, (buyerUtility M b i / M.budget i) * b i j := by rw [← Finset.mul_sum, hbi_s.2.1]
      _ = ∑ j, (M.val i j / marketPrice b j) * b i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases eq_or_lt_of_le (hbi_s.1 j) with h0 | hpos
          · simp [← h0]
          · have hx_pos : 0 < tradingPostAlloc b i j := by
              rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
              exact div_pos hpos (hp_pos j)
            rw [hsupp i j hx_pos, buyerUtility_def]
  · rintro ⟨heff, hp_pos, hmax_all⟩
    have hb_bid : b ∈ bidProfileSet M :=
      mem_bidProfileSet_iff.mpr fun i ↦
        effectiveBidSet_subset_bidSet M i (mem_effectiveBidProfileSet_iff.mp heff i)
    have hb_nn : ∀ i j, 0 ≤ b i j :=
      fun i j ↦ (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb_bid i)).1 j
    refine ⟨hb_bid, isMarketEquilibrium_of_bangPerBuck
      (fun i j ↦ tradingPostAlloc_nonneg hb_nn i j) hp_pos
      (fun j ↦ sum_tradingPostAlloc_eq_one_of_pos hb_nn (hp_pos j))
      (fun i ↦ (sum_tradingPostAlloc_mul_marketPrice hb_nn i).trans
        (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb_bid i)).2)
      fun i j ↦ ?_⟩
    have hθ : ∀ k, 0 ≤ prePrice i b k := fun k ↦ Finset.sum_nonneg fun l _ ↦ hb_nn l k
    have hbi : b i ∈ effectiveBidSet M i := mem_effectiveBidProfileSet_iff.mp heff i
    have hp_i : ∀ k, 0 < M.val i k → 0 < prePrice i b k + b i k := fun k _ ↦ by
      rw [prePrice_add_bid]; exact hp_pos k
    have hlin := (isMaxOn_logPriceUtility_iff M hθ hbi hp_i).mp (hmax_all i)
    simp_rw [prePrice_add_bid] at hlin
    have hw := effectiveBidSet_weights_le_and_eq M hbi hlin
    have hnum_eq : ∑ k, (M.val i k / marketPrice b k) * b i k =
        bundleUtility M i (tradingPostAlloc b i) := by
      rw [bundleUtility_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tradingPostAlloc_def]
      split_ifs with hpos
      · ring
      · have hk0 : b i k = 0 := le_antisymm (not_lt.mp hpos) (hb_nn i k)
        simp [hk0]
    rw [hnum_eq] at hw
    rcases eq_or_lt_of_le (M.val_nonneg i j) with haj0 | haj
    · rw [← haj0, zero_div]
      exact div_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (M.val_nonneg i k) (tradingPostAlloc_nonneg hb_nn i k)) (M.budget_pos i).le
    · exact hw.1 j haj

/-- Equivalence of Nash equilibria of the associated game $\tilde{G}$ on `effectiveBidSet M` and
market equilibrium bid profiles. -/
theorem isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid
    (M : LinearFisherMarket B G) [DecidableEq B] {b : B → G → ℝ} :
    GameTheory.IsNashEquilibriumOn (effectiveBidSet M) (associatedGamePayoff M) b ↔
      IsMarketEquilibriumBid M b := by
  rw [GameTheory.isNashEquilibriumOn_iff, isMarketEquilibriumBid_iff_forall_isMaxOn_logPriceUtility]
  constructor
  · rintro ⟨hmem, hle⟩
    have heff : b ∈ effectiveBidProfileSet M := mem_effectiveBidProfileSet_iff.mpr hmem
    have hb_nn : ∀ i j, 0 ≤ b i j := fun i j ↦ (mem_effectiveBidSet_iff.mp (hmem i)).1 j
    have hθ : ∀ i j, 0 ≤ prePrice i b j := fun i j ↦ Finset.sum_nonneg fun k _ ↦ hb_nn k j
    have hbr_eq : ∀ i, b i = assocBestResponse M i b := fun i ↦ by
      refine (isMaxOn_associatedUtility_iff_eq_assocBestResponse M (hθ i)).mp ⟨hmem i, ?_⟩
      rw [isMaxOn_iff]
      intro z hz
      simpa [Function.update_eq_self] using hle i z hz
    have hp_pos : ∀ j, 0 < marketPrice b j := fun j ↦ by
      obtain ⟨i, haj⟩ := M.good_desired j
      have hp := pos_price_assocBestResponse M (hθ i) haj
      rwa [← hbr_eq i, prePrice_add_bid] at hp
    refine ⟨heff, hp_pos, fun i ↦ ?_⟩
    exact ((isMaxOn_logPriceUtility_iff_eq_assocBestResponse M (hθ i)).mpr (hbr_eq i)).2
  · rintro ⟨heff, hp_pos, hmax_log⟩
    have hmem := mem_effectiveBidProfileSet_iff.mp heff
    have hθ : ∀ i j, 0 ≤ prePrice i b j := fun i j ↦
      Finset.sum_nonneg fun k _ ↦ (mem_effectiveBidSet_iff.mp (hmem k)).1 j
    refine ⟨hmem, fun i y hy ↦ ?_⟩
    have hp_i : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b i j := fun j _ ↦ by
      rw [prePrice_add_bid]; exact hp_pos j
    have hbr_eq : b i = assocBestResponse M i b :=
      (isMaxOn_logPriceUtility_iff_eq_assocBestResponse M (hθ i)).mp ⟨⟨hmem i, hp_i⟩, hmax_log i⟩
    have hmax_assoc :=
      ((isMaxOn_associatedUtility_iff_eq_assocBestResponse M (hθ i)).mpr hbr_eq).2
    have h := isMaxOn_iff.mp hmax_assoc y hy
    simpa [Function.update_eq_self] using h

/-- Equivalence of market equilibrium bid profiles and global maximizers of `potentialPhi` on
`effectiveBidProfileSet M`. -/
theorem isMarketEquilibriumBid_iff_isMaxOn_potentialPhi (M : LinearFisherMarket B G)
    {b : B → G → ℝ} :
    IsMarketEquilibriumBid M b ↔
      b ∈ effectiveBidProfileSet M ∧ IsMaxOn (potentialPhi M) (effectiveBidProfileSet M) b := by
  classical
  constructor
  · intro hME
    obtain ⟨heff, hp_pos⟩ := hME.mem_effectiveBidProfileSet
    obtain ⟨_, _, hu_pos, hbang, hsupp⟩ := hME.2.pos_price_and_bangPerBuck
    refine ⟨heff, isMaxOn_iff.mpr fun b' hb' ↦ ?_⟩
    have hdecomp := potentialPhi_eq_linearApprox_sub_priceKL_of_pos_price M Finset.univ hb' heff
      (fun i hi ↦ absurd (Finset.mem_univ i) hi) hp_pos
    have hb_nn : ∀ i j, 0 ≤ b i j :=
      fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff i)).1 j
    have hb'_nn : ∀ i j, 0 ≤ b' i j :=
      fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb' i)).1 j
    have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv (marketPrice b') (marketPrice b) := by
      refine InformationTheory.discreteKLDiv_nonneg_of_sum_le
        (fun j ↦ Finset.sum_nonneg fun i _ ↦ hb'_nn i j)
        (fun j ↦ (hp_pos j).le) ?_ (fun j hj ↦ absurd hj (hp_pos j).ne')
      have hb'_bid : b' ∈ bidProfileSet M :=
        mem_bidProfileSet_iff.mpr fun i ↦
          effectiveBidSet_subset_bidSet M i (mem_effectiveBidProfileSet_iff.mp hb' i)
      rw [sum_marketPrice_eq_totalBudget hb'_bid, sum_marketPrice_eq_totalBudget hME.1]
    have hgrad_nonpos :
        ∑ i ∈ Finset.univ, ∑ j, Real.log (M.val i j / marketPrice b j) * (b' i j - b i j) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      set c := bundleUtility M i (tradingPostAlloc b i) / M.budget i
      have hc_pos : 0 < c := div_pos (hu_pos i) (M.budget_pos i)
      have hbi_s := mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff i)
      have hb'i_s := mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp hb' i)
      have hterm_le : ∀ j, Real.log (M.val i j / marketPrice b j) * (b' i j - b i j) ≤
          Real.log c * (b' i j - b i j) := fun j ↦ by
        rcases eq_or_lt_of_le (M.val_nonneg i j) with haj0 | haj
        · simp [hbi_s.2.2 j haj0.symm, hb'i_s.2.2 j haj0.symm]
        · rcases eq_or_lt_of_le (hb_nn i j) with hbij0 | hbij_pos
          · rw [← hbij0, sub_zero]
            exact mul_le_mul_of_nonneg_right
              (Real.log_le_log (div_pos haj (hp_pos j)) (hbang i j)) (hb'_nn i j)
          · have hx_pos : 0 < tradingPostAlloc b i j := by
              rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij_pos h)]
              exact div_pos hbij_pos (hp_pos j)
            rw [hsupp i j hx_pos]
      calc
        ∑ j, Real.log (M.val i j / marketPrice b j) * (b' i j - b i j)
          ≤ ∑ j, Real.log c * (b' i j - b i j) := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = Real.log c * ((∑ j, b' i j) - ∑ j, b i j) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = 0 := by rw [hb'i_s.2.1, hbi_s.2.1, sub_self, mul_zero]
    rw [potentialLinearApprox_def] at hdecomp
    linarith
  · rintro ⟨heff, hmax⟩
    have hne := (isExactPotentialOn_potentialPhi M).isNashEquilibriumOn_of_isMaxOn heff hmax
    exact (isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid M).mp hne

/-- Pure-strategy Nash equilibria of $\tilde{G}$ on `effectiveBidSet M` coincide with market
equilibrium bid profiles. -/
theorem setOf_isNashEquilibriumOn_eq_isMarketEquilibriumBid (M : LinearFisherMarket B G)
    [DecidableEq B] :
    {b | GameTheory.IsNashEquilibriumOn (effectiveBidSet M) (associatedGamePayoff M) b} =
      {b | IsMarketEquilibriumBid M b} :=
  Set.ext fun _ ↦ isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid M

/-- Market equilibrium bid profiles coincide with global maximizers of `potentialPhi` on
`effectiveBidProfileSet M`. -/
theorem setOf_isMarketEquilibriumBid_eq_isMaxOn_potentialPhi (M : LinearFisherMarket B G) :
    {b | IsMarketEquilibriumBid M b} =
      {b ∈ effectiveBidProfileSet M | IsMaxOn (potentialPhi M) (effectiveBidProfileSet M) b} :=
  Set.ext fun _ ↦ isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M

/-- Positive-valuation specialization of `setOf_isNashEquilibriumOn_eq_isMarketEquilibriumBid` on
the full strategy sets `bidSet M`. -/
theorem setOf_isNashEquilibriumOn_bidSet_eq_isMarketEquilibriumBid (M : LinearFisherMarket B G)
    [DecidableEq B] (hpos : ∀ i j, 0 < M.val i j) :
    {b | GameTheory.IsNashEquilibriumOn (bidSet M) (associatedGamePayoff M) b} =
      {b | IsMarketEquilibriumBid M b} := by
  have heq : effectiveBidSet M = bidSet M := funext (effectiveBidSet_eq_bidSet_of_pos M hpos)
  rw [← heq, setOf_isNashEquilibriumOn_eq_isMarketEquilibriumBid]

/-- Positive-valuation specialization of `setOf_isMarketEquilibriumBid_eq_isMaxOn_potentialPhi` on
`bidProfileSet M`. -/
theorem setOf_isMarketEquilibriumBid_eq_isMaxOn_bidProfileSet_potentialPhi
    (M : LinearFisherMarket B G) (hpos : ∀ i j, 0 < M.val i j) :
    {b | IsMarketEquilibriumBid M b} =
      {b ∈ bidProfileSet M | IsMaxOn (potentialPhi M) (bidProfileSet M) b} := by
  have heq : effectiveBidProfileSet M = bidProfileSet M := by
    ext b
    simp [effectiveBidSet_eq_bidSet_of_pos M hpos]
  rw [← heq, setOf_isMarketEquilibriumBid_eq_isMaxOn_potentialPhi]

/-- Every linear Fisher market admits at least one market equilibrium bid profile. -/
theorem exists_isMarketEquilibriumBid (M : LinearFisherMarket B G) :
    ∃ b, IsMarketEquilibriumBid M b := by
  obtain ⟨b, hb, hmax⟩ := (isCompact_effectiveBidProfileSet M).exists_isMaxOn
    (effectiveBidProfileSet_nonempty M) (continuousOn_potentialPhi M)
  exact ⟨b, (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mpr ⟨hb, hmax⟩⟩

/-- Nonemptiness of the set of market equilibrium bid profiles. -/
theorem nonempty_setOf_isMarketEquilibriumBid (M : LinearFisherMarket B G) :
    {b | IsMarketEquilibriumBid M b}.Nonempty :=
  exists_isMarketEquilibriumBid M

/-- Every linear Fisher market admits a competitive equilibrium `(X, p)`. -/
theorem exists_isMarketEquilibrium (M : LinearFisherMarket B G) :
    ∃ X p, IsMarketEquilibrium M X p := by
  obtain ⟨b, _, hME⟩ := exists_isMarketEquilibriumBid M
  exact ⟨tradingPostAlloc b, marketPrice b, hME⟩

/-- Compactness of the set of market equilibrium bid profiles `{b | IsMarketEquilibriumBid M b}`. -/
theorem isCompact_setOf_isMarketEquilibriumBid (M : LinearFisherMarket B G) :
    IsCompact {b | IsMarketEquilibriumBid M b} := by
  classical
  rw [← setOf_isNashEquilibriumOn_eq_isMarketEquilibriumBid M]
  exact GameTheory.isCompact_setOf_isNashEquilibriumOn (isCompact_effectiveBidSet M)
    fun i ↦ (continuous_associatedUtility M i).continuousOn

/-- Maximum value $\Phi^*$ of `potentialPhi M` over `effectiveBidProfileSet M`. -/
noncomputable def potentialPhiMax (M : LinearFisherMarket B G) : ℝ :=
  potentialPhi M (exists_isMarketEquilibriumBid M).choose

theorem potentialPhiMax_def (M : LinearFisherMarket B G) :
    potentialPhiMax M = potentialPhi M (exists_isMarketEquilibriumBid M).choose := by rfl

/-- Every `b ∈ effectiveBidProfileSet M` satisfies `potentialPhi M b ≤ potentialPhiMax M`. -/
theorem potentialPhi_le_potentialPhiMax (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M b ≤ potentialPhiMax M := by
  have hspec := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp
    (exists_isMarketEquilibriumBid M).choose_spec
  exact isMaxOn_iff.mp hspec.2 b hb

/-- On `effectiveBidProfileSet M`, `potentialPhi M b = potentialPhiMax M` holds if and only if `b`
is a market equilibrium bid profile. -/
theorem potentialPhi_eq_potentialPhiMax_iff_isMarketEquilibriumBid (M : LinearFisherMarket B G)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) :
    potentialPhi M b = potentialPhiMax M ↔ IsMarketEquilibriumBid M b := by
  have hb_star_ME := (exists_isMarketEquilibriumBid M).choose_spec
  obtain ⟨hb_star_eff, hb_star_max⟩ :=
    (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp hb_star_ME
  constructor
  · intro heq
    refine (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mpr ⟨hb, isMaxOn_iff.mpr ?_⟩
    intro z hz
    rw [heq]
    exact potentialPhi_le_potentialPhiMax M hz
  · intro hME
    obtain ⟨_, hmax⟩ := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp hME
    exact le_antisymm (potentialPhi_le_potentialPhiMax M hb)
      (isMaxOn_iff.mp hmax _ hb_star_eff)

/-- Every non-equilibrium profile `b ∈ effectiveBidProfileSet M` achieves strictly smaller
potential than `potentialPhiMax M`. -/
theorem potentialPhi_lt_potentialPhiMax_of_not_isMarketEquilibriumBid (M : LinearFisherMarket B G)
    {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) (hnot : ¬ IsMarketEquilibriumBid M b) :
    potentialPhi M b < potentialPhiMax M :=
  lt_of_le_of_ne (potentialPhi_le_potentialPhiMax M hb)
    fun heq ↦ hnot ((potentialPhi_eq_potentialPhiMax_iff_isMarketEquilibriumBid M hb).mp heq)

/-- Every market equilibrium `(X, p)` arises via the trading post mechanism from the bid profile
`b_{ij} = X_{ij} * p_j`. -/
theorem IsMarketEquilibrium.isMarketEquilibriumBid_mul {M : LinearFisherMarket B G}
    {X : B → G → ℝ} {p : G → ℝ} (hME : IsMarketEquilibrium M X p) :
    IsMarketEquilibriumBid M (fun i j ↦ X i j * p j) ∧
      marketPrice (fun i j ↦ X i j * p j) = p ∧
      tradingPostAlloc (fun i j ↦ X i j * p j) = X := by
  obtain ⟨hp_pos, hbud_eq, _, _, _⟩ := hME.pos_price_and_bangPerBuck
  set b : B → G → ℝ := fun i j ↦ X i j * p j
  have hb_bid : b ∈ bidProfileSet M := by
    rw [mem_bidProfileSet_iff]
    exact fun i ↦ mem_bidSet_iff.mpr
      ⟨fun j ↦ mul_nonneg (hME.1 i j) (hp_pos j).le, hbud_eq i⟩
  have hp_eq : marketPrice b = p := by
    ext j
    simp only [marketPrice_apply, b, ← Finset.sum_mul, hME.2.2.1 j, one_mul]
  have hX_eq : tradingPostAlloc b = X := by
    ext i j
    rw [tradingPostAlloc_def, hp_eq]
    split_ifs with hpos
    · exact mul_div_cancel_right₀ (X i j) (hp_pos j).ne'
    · have hnn : 0 ≤ X i j * p j := mul_nonneg (hME.1 i j) (hp_pos j).le
      have hzero : X i j * p j = 0 := le_antisymm (not_lt.mp hpos) hnn
      exact ((mul_eq_zero.mp hzero).resolve_right (hp_pos j).ne').symm
  refine ⟨⟨hb_bid, ?_⟩, hp_eq, hX_eq⟩
  rwa [hp_eq, hX_eq]

/-- Uniqueness of equilibrium market prices across market equilibrium bid profiles. -/
theorem IsMarketEquilibriumBid.marketPrice_eq {M : LinearFisherMarket B G}
    {b₁ b₂ : B → G → ℝ} (h₁ : IsMarketEquilibriumBid M b₁) (h₂ : IsMarketEquilibriumBid M b₂) :
    marketPrice b₁ = marketPrice b₂ := by
  obtain ⟨heff₁, hmax₁⟩ := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp h₁
  obtain ⟨heff₂, hmax₂⟩ := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp h₂
  by_contra hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  let mid : B → G → ℝ := (2⁻¹ : ℝ) • b₁ + (2⁻¹ : ℝ) • b₂
  have hmid_eff : mid ∈ effectiveBidProfileSet M :=
    convex_effectiveBidProfileSet M heff₁ heff₂ (by norm_num) (by norm_num) (by norm_num)
  have h₁_nn : ∀ i j, 0 ≤ b₁ i j :=
    fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff₁ i)).1 j
  have h₂_nn : ∀ i j, 0 ≤ b₂ i j :=
    fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff₂ i)).1 j
  have hp_mid : ∀ j, marketPrice mid j = (2⁻¹ : ℝ) * marketPrice b₁ j +
      (2⁻¹ : ℝ) * marketPrice b₂ j := fun j ↦ by
    simp only [mid, marketPrice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin1 : (2⁻¹ : ℝ) * (∑ i, ∑ j, b₁ i j * Real.log (M.val i j)) +
      (2⁻¹ : ℝ) * (∑ i, ∑ j, b₂ i j * Real.log (M.val i j)) =
      ∑ i, ∑ j, mid i j * Real.log (M.val i j) := by
    simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hle_good : ∀ j ∈ Finset.univ,
      (2⁻¹ : ℝ) * (marketPrice b₁ j + Real.negMulLog (marketPrice b₁ j)) +
          (2⁻¹ : ℝ) * (marketPrice b₂ j + Real.negMulLog (marketPrice b₂ j)) ≤
        marketPrice mid j + Real.negMulLog (marketPrice mid j) := fun j _ ↦ by
    have hp₁_nn : 0 ≤ marketPrice b₁ j := Finset.sum_nonneg fun i _ ↦ h₁_nn i j
    have hp₂_nn : 0 ≤ marketPrice b₂ j := Finset.sum_nonneg fun i _ ↦ h₂_nn i j
    have hconc := Real.concaveOn_negMulLog.2 hp₁_nn hp₂_nn
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, ← hp_mid j] at hconc
    linarith [hp_mid j]
  have hlt_good :
      (2⁻¹ : ℝ) * (marketPrice b₁ j₀ + Real.negMulLog (marketPrice b₁ j₀)) +
          (2⁻¹ : ℝ) * (marketPrice b₂ j₀ + Real.negMulLog (marketPrice b₂ j₀)) <
        marketPrice mid j₀ + Real.negMulLog (marketPrice mid j₀) := by
    have hp₁_nn : 0 ≤ marketPrice b₁ j₀ := Finset.sum_nonneg fun i _ ↦ h₁_nn i j₀
    have hp₂_nn : 0 ≤ marketPrice b₂ j₀ := Finset.sum_nonneg fun i _ ↦ h₂_nn i j₀
    have hsconc := Real.strictConcaveOn_negMulLog.2 hp₁_nn hp₂_nn hj₀
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, ← hp_mid j₀] at hsconc
    linarith [hp_mid j₀]
  have hsum_lt := Finset.sum_lt_sum hle_good ⟨j₀, Finset.mem_univ j₀, hlt_good⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  have hphi_lt : (2⁻¹ : ℝ) * potentialPhi M b₁ + (2⁻¹ : ℝ) * potentialPhi M b₂ <
      potentialPhi M mid := by
    rw [potentialPhi_def, potentialPhi_def, potentialPhi_def]
    linarith [hlin1]
  have hle₁ := isMaxOn_iff.mp hmax₁ mid hmid_eff
  have hle₂ := isMaxOn_iff.mp hmax₂ mid hmid_eff
  linarith

/-- Uniqueness of competitive equilibrium prices `p` in any linear Fisher market. -/
theorem IsMarketEquilibrium.price_eq {M : LinearFisherMarket B G}
    {X₁ X₂ : B → G → ℝ} {p₁ p₂ : G → ℝ}
    (h₁ : IsMarketEquilibrium M X₁ p₁) (h₂ : IsMarketEquilibrium M X₂ p₂) :
    p₁ = p₂ := by
  obtain ⟨hb₁, hp₁, _⟩ := h₁.isMarketEquilibriumBid_mul
  obtain ⟨hb₂, hp₂, _⟩ := h₂.isMarketEquilibriumBid_mul
  rw [← hp₁, ← hp₂]
  exact hb₁.marketPrice_eq hb₂

/-- Uniqueness of competitive equilibrium buyer utilities in any linear Fisher market. -/
theorem IsMarketEquilibrium.bundleUtility_eq {M : LinearFisherMarket B G}
    {X₁ X₂ : B → G → ℝ} {p₁ p₂ : G → ℝ}
    (h₁ : IsMarketEquilibrium M X₁ p₁) (h₂ : IsMarketEquilibrium M X₂ p₂) (i : B) :
    bundleUtility M i (X₁ i) = bundleUtility M i (X₂ i) := by
  have hp := h₁.price_eq h₂
  subst hp
  obtain ⟨hp_pos, hbud₁, _, hbang₁, hsupp₁⟩ := h₁.pos_price_and_bangPerBuck
  obtain ⟨_, hbud₂, _, hbang₂, hsupp₂⟩ := h₂.pos_price_and_bangPerBuck
  have hle_of : ∀ {Y Z : B → G → ℝ}, (∀ k j, 0 ≤ Y k j) → (∀ k, ∑ j, Y k j * p₁ j = M.budget k) →
      (∀ k j, 0 < Y k j → M.val k j / p₁ j = bundleUtility M k (Y k) / M.budget k) →
      (∀ k j, M.val k j / p₁ j ≤ bundleUtility M k (Z k) / M.budget k) →
      bundleUtility M i (Y i) ≤ bundleUtility M i (Z i) := by
    intro Y Z hY_nn hY_bud hY_supp hZ_bang
    have hex_j : ∃ j, 0 < Y i j := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j, Y i j * p₁ j = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [le_antisymm (hnone j) (hY_nn i j), zero_mul]
      linarith [hY_bud i, M.budget_pos i]
    obtain ⟨j, hj⟩ := hex_j
    have hdiv_le : bundleUtility M i (Y i) / M.budget i ≤
        bundleUtility M i (Z i) / M.budget i := by
      rw [← hY_supp i j hj]
      exact hZ_bang i j
    exact (div_le_div_iff_of_pos_right (M.budget_pos i)).mp hdiv_le
  exact le_antisymm (hle_of h₁.1 hbud₁ hsupp₁ hbang₂) (hle_of h₂.1 hbud₂ hsupp₂ hbang₁)

/-- Uniqueness of buyer utilities across market equilibrium bid profiles. -/
theorem IsMarketEquilibriumBid.buyerUtility_eq {M : LinearFisherMarket B G}
    {b₁ b₂ : B → G → ℝ} (h₁ : IsMarketEquilibriumBid M b₁) (h₂ : IsMarketEquilibriumBid M b₂)
    (i : B) :
    buyerUtility M b₁ i = buyerUtility M b₂ i :=
  h₁.2.bundleUtility_eq h₂.2 i

/-- Canonical unique equilibrium price vector $p^*$ of a linear Fisher market `M`. -/
noncomputable def equilibriumPrice (M : LinearFisherMarket B G) : G → ℝ :=
  marketPrice (exists_isMarketEquilibriumBid M).choose

theorem equilibriumPrice_def (M : LinearFisherMarket B G) :
    equilibriumPrice M = marketPrice (exists_isMarketEquilibriumBid M).choose := by rfl

/-- Strict positivity of every coordinate of `equilibriumPrice M`. -/
theorem equilibriumPrice_pos (M : LinearFisherMarket B G) (j : G) :
    0 < equilibriumPrice M j :=
  ((exists_isMarketEquilibriumBid M).choose_spec.mem_effectiveBidProfileSet).2 j

/-- Every market equilibrium bid profile induces `equilibriumPrice M`. -/
theorem IsMarketEquilibriumBid.marketPrice_eq_equilibriumPrice {M : LinearFisherMarket B G}
    {b : B → G → ℝ} (hb : IsMarketEquilibriumBid M b) :
    marketPrice b = equilibriumPrice M :=
  hb.marketPrice_eq (exists_isMarketEquilibriumBid M).choose_spec

/-- Every competitive equilibrium `(X, p)` has price vector `p = equilibriumPrice M`. -/
theorem IsMarketEquilibrium.eq_equilibriumPrice {M : LinearFisherMarket B G}
    {X : B → G → ℝ} {p : G → ℝ} (hME : IsMarketEquilibrium M X p) :
    p = equilibriumPrice M :=
  hME.price_eq (exists_isMarketEquilibriumBid M).choose_spec.2

/-- Convexity of the set of market equilibrium bid profiles `{b | IsMarketEquilibriumBid M b}`. -/
theorem convex_setOf_isMarketEquilibriumBid (M : LinearFisherMarket B G) :
    Convex ℝ {b | IsMarketEquilibriumBid M b} := by
  intro b₁ h₁ b₂ h₂ a c ha hc hac
  obtain ⟨heff₁, hmax₁⟩ := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp h₁
  obtain ⟨heff₂, hmax₂⟩ := (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mp h₂
  have hcomb_eff : a • b₁ + c • b₂ ∈ effectiveBidProfileSet M :=
    convex_effectiveBidProfileSet M heff₁ heff₂ ha hc hac
  refine (isMarketEquilibriumBid_iff_isMaxOn_potentialPhi M).mpr ⟨hcomb_eff, isMaxOn_iff.mpr ?_⟩
  intro z hz
  have h₁_nn : ∀ i j, 0 ≤ b₁ i j :=
    fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff₁ i)).1 j
  have h₂_nn : ∀ i j, 0 ≤ b₂ i j :=
    fun i j ↦ (mem_effectiveBidSet_iff.mp (mem_effectiveBidProfileSet_iff.mp heff₂ i)).1 j
  have hconc := (concaveOn_potentialPhi_nonneg M).2 h₁_nn h₂_nn ha hc hac
  simp only [smul_eq_mul] at hconc
  have hz₁ : potentialPhi M z ≤ potentialPhi M b₁ := isMaxOn_iff.mp hmax₁ z hz
  have hz₂ : potentialPhi M z ≤ potentialPhi M b₂ := isMaxOn_iff.mp hmax₂ z hz
  have hcomb_ge : potentialPhi M z ≤ a * potentialPhi M b₁ + c * potentialPhi M b₂ := by
    calc
      potentialPhi M z = (a + c) * potentialPhi M z := by rw [hac, one_mul]
      _ = a * potentialPhi M z + c * potentialPhi M z := add_mul a c _
      _ ≤ a * potentialPhi M b₁ + c * potentialPhi M b₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hc)
  exact hcomb_ge.trans hconc

/-- Convexity of the set of market equilibrium allocations `{X | ∃ p, IsMarketEquilibrium M X p}`.
-/
theorem convex_setOf_isMarketEquilibrium (M : LinearFisherMarket B G) :
    Convex ℝ {X : B → G → ℝ | ∃ p, IsMarketEquilibrium M X p} := by
  intro X₁ ⟨p₁, h₁⟩ X₂ ⟨p₂, h₂⟩ a c ha hc hac
  have hp₂_eq : p₂ = p₁ := h₂.price_eq h₁
  rw [hp₂_eq] at h₂
  obtain ⟨hp_pos, hbud₁, _, hbang₁, _⟩ := h₁.pos_price_and_bangPerBuck
  obtain ⟨_, hbud₂, _, _, _⟩ := h₂.pos_price_and_bangPerBuck
  have hu_eq : ∀ i, bundleUtility M i (X₂ i) = bundleUtility M i (X₁ i) := h₂.bundleUtility_eq h₁
  refine ⟨p₁, isMarketEquilibrium_of_bangPerBuck
    (fun i j ↦ add_nonneg (mul_nonneg ha (h₁.1 i j)) (mul_nonneg hc (h₂.1 i j))) hp_pos
    (fun j ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_)⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h₁.2.2.1 j, h₂.2.2.1 j, mul_one, hac]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j, a * X₁ i j * p₁ j = a * ∑ j, X₁ i j * p₁ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j, c * X₂ i j * p₁ j = c * ∑ j, X₂ i j * p₁ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hbud₁ i, hbud₂ i, ← add_mul, hac, one_mul]
  · have hu_comb : bundleUtility M i ((a • X₁ + c • X₂) i) = bundleUtility M i (X₁ i) := by
      rw [bundleUtility_def]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k, M.val i k * (a * X₁ i k) = a * bundleUtility M i (X₁ i) := by
        rw [bundleUtility_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ∑ k, M.val i k * (c * X₂ i k) = c * bundleUtility M i (X₂ i) := by
        rw [bundleUtility_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2, hu_eq i, ← add_mul, hac, one_mul]
    rw [hu_comb]
    exact hbang₁ i j

/-- Market equilibrium allocations maximize the Eisenberg–Gale Nash social welfare
`nashSocialWelfare M X = ∏ i, (bundleUtility M i (X i)) ^ (M.budget i)` over all nonnegative
market-clearing allocations `X`. -/
theorem IsMarketEquilibrium.nashSocialWelfare_le {M : LinearFisherMarket B G}
    {X_star : B → G → ℝ} {p_star : G → ℝ} (hME : IsMarketEquilibrium M X_star p_star)
    {X : B → G → ℝ} (hX_nn : ∀ i j, 0 ≤ X i j) (hX_clear : ∀ j, ∑ i, X i j = 1) :
    nashSocialWelfare M X ≤ nashSocialWelfare M X_star := by
  classical
  obtain ⟨hp_pos, hbud_eq, hu_star_pos, hbang, _⟩ := hME.pos_price_and_bangPerBuck
  have hnsw_star_nn : 0 ≤ nashSocialWelfare M X_star :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu_star_pos i).le _
  by_cases hzero : ∃ i, bundleUtility M i (X i) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : nashSocialWelfare M X = 0 := by
      rw [nashSocialWelfare_def]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀, Real.zero_rpow (M.budget_pos i₀).ne']
    rw [hprod0]
    exact hnsw_star_nn
  · push Not at hzero
    have hu_pos : ∀ i, 0 < bundleUtility M i (X i) := fun i ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.val_nonneg i j) (hX_nn i j))
        (Ne.symm (hzero i))
    have hlog_bound : ∀ i,
        Real.log (bundleUtility M i (X i)) * M.budget i -
            Real.log (bundleUtility M i (X_star i)) * M.budget i ≤
          (∑ j, X i j * p_star j) - M.budget i := fun i ↦ by
      have hu_le : bundleUtility M i (X i) ≤
          (bundleUtility M i (X_star i) / M.budget i) * ∑ j, X i j * p_star j := by
        calc
          bundleUtility M i (X i) = ∑ j, (M.val i j / p_star j) * (X i j * p_star j) := by
            rw [bundleUtility_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [(hp_pos j).ne']
          _ ≤ ∑ j, (bundleUtility M i (X_star i) / M.budget i) * (X i j * p_star j) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hbang i j) (mul_nonneg (hX_nn i j) (hp_pos j).le)
          _ = (bundleUtility M i (X_star i) / M.budget i) * ∑ j, X i j * p_star j := by
            rw [← Finset.mul_sum]
      have hratio_pos : 0 < bundleUtility M i (X i) / bundleUtility M i (X_star i) :=
        div_pos (hu_pos i) (hu_star_pos i)
      have hratio_le : bundleUtility M i (X i) / bundleUtility M i (X_star i) ≤
          (∑ j, X i j * p_star j) / M.budget i := by
        rw [div_le_iff₀ (hu_star_pos i)]
        calc
          bundleUtility M i (X i) ≤
            (bundleUtility M i (X_star i) / M.budget i) * ∑ j, X i j * p_star j := hu_le
          _ = ((∑ j, X i j * p_star j) / M.budget i) * bundleUtility M i (X_star i) := by ring
      have hlog_le := (Real.log_le_sub_one_of_pos hratio_pos).trans (sub_le_sub_right hratio_le 1)
      rw [Real.log_div (hu_pos i).ne' (hu_star_pos i).ne'] at hlog_le
      have hmul := mul_le_mul_of_nonneg_right hlog_le (M.budget_pos i).le
      have hrhs : ((∑ j, X i j * p_star j) / M.budget i - 1) * M.budget i =
          (∑ j, X i j * p_star j) - M.budget i := by
        rw [sub_mul, div_mul_cancel₀ _ (M.budget_pos i).ne', one_mul]
      linarith
    have hsum_le : ∑ i, Real.log (bundleUtility M i (X i)) * M.budget i ≤
        ∑ i, Real.log (bundleUtility M i (X_star i)) * M.budget i := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlog_bound i
      simp only [Finset.sum_sub_distrib] at hsum
      have hsum_X : ∑ i, ∑ j, X i j * p_star j = ∑ j, p_star j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hX_clear j, one_mul]
      have hsum_B : ∑ i, M.budget i = ∑ j, p_star j := by
        simp_rw [← hbud_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, hME.2.2.1 j, one_mul]
      linarith
    have hexp_eq : ∀ {Y : B → G → ℝ}, (∀ i, 0 < bundleUtility M i (Y i)) →
        nashSocialWelfare M Y = Real.exp (∑ i, Real.log (bundleUtility M i (Y i)) * M.budget i) :=
      fun hY_pos ↦ by
        rw [nashSocialWelfare_def, Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_def_of_pos (hY_pos i) (M.budget i)
    rw [hexp_eq hu_pos, hexp_eq hu_star_pos]
    exact Real.exp_le_exp.mpr hsum_le

end EquilibriumAndPotential

end Papers.arxiv_2307_04108
