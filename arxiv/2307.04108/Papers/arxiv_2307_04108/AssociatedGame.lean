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

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2307_04108.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# The Associated Game: Exact Potential, Concavity, and Variational Optimality

This module formalizes the exact-potential, concavity, and first-order variational foundations of
Section 3 and Appendix A of Kolumbus, Levy, and Nisan (`arXiv:2307.04108v2`) under standard Lean
axioms:

- **Exact potential, continuity, and compactness**: `potentialPhi` is an exact potential for
  `associatedGamePayoff` (`isExactPotential_potentialPhi`, `isExactPotentialOn_potentialPhi`),
  `potentialPhi` and `associatedUtility` are continuous, and the strategy sets and profile spaces
  are nonempty, convex, and compact.
- **Strict and quantitative strong concavity**: unilateral strict concavity of `associatedUtility`
  and `logPriceUtility`, concavity of `potentialPhi` and `logPriceUtility`, and the quantitative
  `(2 * totalBudget M)⁻¹`-strong concavity lower bound at best responses.
- **Variational characterizations and simplex weight equalization**: positive-price attainment at
  maximizers, first-order optimality criteria for `logPriceUtility` and `associatedUtility`, and
  linear weight equalization on `Convexity.StdSimplex` and the effective bid simplex.

## Source correspondence

- `\label{sec:associated-game}`, `\label{thm:potential}`: `associatedGamePayoff`,
  `logPriceGamePayoff`, `associatedUtility_update_sub`, `isExactPotential_potentialPhi`,
  `isExactPotentialOn_potentialPhi`, `isExactPotentialOn_bidSet_potentialPhi`,
  `continuous_potentialPhi`, `continuousOn_potentialPhi`.
- `\label{lemma:strictly_concave}`: `strictConcaveOn_associatedUtility_nonneg`,
  `strictConcaveOn_associatedUtility_bidSet`, `strictConcaveOn_associatedUtility_effectiveBidSet`,
  `concaveOn_logPriceUtility`, `strictConcaveOn_logPriceUtility_of_pos`,
  `strictConcaveOn_logPriceUtility_effectiveBidSet`,
  `associatedUtility_bestResponse_strongConcave_bound`.
- `\label{lemma:br_argmax}`: `pos_price_of_isMaxOn_associatedUtility`,
  `isMaxOn_logPriceUtility_iff`, `isMaxOn_associatedUtility_iff`,
  `isMaxOn_associatedUtility_bidSet_iff`.
- `\label{lemma:weights_are_equal}`: `simplex_weights_le_and_eq`,
  `effectiveBidSet_weights_le_and_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset
open scoped Topology

/-! ### 1. Exact Potential, Strategy-Space Compactness, and Continuity -/

section PotentialAndTopology

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Payoff family of the associated game $\tilde{G}$: `associatedUtility M b i`. -/
noncomputable abbrev associatedGamePayoff (M : LinearFisherMarket B G) (i : B)
    (b : B → G → ℝ) : ℝ :=
  associatedUtility M b i

/-- Payoff family of the auxiliary log-price game $G'$: `logPriceUtility M b i`. -/
noncomputable abbrev logPriceGamePayoff (M : LinearFisherMarket B G) (i : B)
    (b : B → G → ℝ) : ℝ :=
  logPriceUtility M b i

/-- Unilateral deviations by buyer `i` change `associatedUtility` and `potentialPhi` identically. -/
theorem associatedUtility_update_sub (M : LinearFisherMarket B G) [DecidableEq B]
    (b : B → G → ℝ) (i : B) (b_i' : G → ℝ) :
    associatedUtility M (Function.update b i b_i') i - associatedUtility M b i =
      potentialPhi M (Function.update b i b_i') - potentialPhi M b := by
  have hsum_upd :
      ∑ k, ∑ j, Function.update b i b_i' k j * Real.log (M.val k j) =
        (∑ j, b_i' j * Real.log (M.val i j)) +
          ∑ k ∈ Finset.univ.erase i, ∑ j, b k j * Real.log (M.val k j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hsum_b := (Finset.add_sum_erase Finset.univ
    (fun k ↦ ∑ j, b k j * Real.log (M.val k j)) (Finset.mem_univ i)).symm
  rw [associatedUtility_def, associatedUtility_def, potentialPhi_def, potentialPhi_def,
    Function.update_self, hsum_upd, hsum_b]
  ring

/-- `potentialPhi M` is an unconstrained exact potential for `associatedGamePayoff M`. -/
theorem isExactPotential_potentialPhi (M : LinearFisherMarket B G) [DecidableEq B] :
    GameTheory.IsExactPotential (associatedGamePayoff M) (potentialPhi M) :=
  fun b i b_i' ↦ associatedUtility_update_sub M b i b_i'

/-- `potentialPhi M` is an exact potential for `associatedGamePayoff M` on `effectiveBidSet M`. -/
theorem isExactPotentialOn_potentialPhi (M : LinearFisherMarket B G) [DecidableEq B] :
    GameTheory.IsExactPotentialOn (effectiveBidSet M) (associatedGamePayoff M) (potentialPhi M) :=
  (isExactPotential_potentialPhi M).isExactPotentialOn (effectiveBidSet M)

/-- `potentialPhi M` is an exact potential for `associatedGamePayoff M` on `bidSet M`. -/
theorem isExactPotentialOn_bidSet_potentialPhi (M : LinearFisherMarket B G) [DecidableEq B] :
    GameTheory.IsExactPotentialOn (bidSet M) (associatedGamePayoff M) (potentialPhi M) :=
  (isExactPotential_potentialPhi M).isExactPotentialOn (bidSet M)

omit [Fintype G] in
/-- Continuity of `marketPrice` in the bid profile `b`. -/
theorem continuous_marketPrice : Continuous (marketPrice (B := B) (G := G)) :=
  continuous_pi fun j ↦ by simp_rw [marketPrice_apply]; fun_prop

/-- Continuity of buyer `i`'s `associatedUtility` on `B → G → ℝ`. -/
theorem continuous_associatedUtility (M : LinearFisherMarket B G) (i : B) :
    Continuous fun b ↦ associatedUtility M b i := by
  simp_rw [associatedUtility_def, marketPrice_apply]; fun_prop

/-- Continuity of `potentialPhi M` on `B → G → ℝ`. -/
theorem continuous_potentialPhi (M : LinearFisherMarket B G) :
    Continuous (potentialPhi M) := by
  have heq : potentialPhi M = fun b ↦
      (∑ i, ∑ j, b i j * Real.log (M.val i j)) +
        ∑ j, ((∑ i, b i j) + Real.negMulLog (∑ i, b i j)) :=
    funext fun b ↦ by simp_rw [potentialPhi_def, marketPrice_apply]
  rw [heq]; fun_prop

/-- Continuity of `potentialPhi M` on `effectiveBidProfileSet M`. -/
theorem continuousOn_potentialPhi (M : LinearFisherMarket B G) :
    ContinuousOn (potentialPhi M) (effectiveBidProfileSet M) :=
  (continuous_potentialPhi M).continuousOn

/-- Continuity of `potentialPhi M` on `{b | ∀ i j, 0 ≤ b i j}`. -/
theorem continuousOn_potentialPhi_nonneg (M : LinearFisherMarket B G) :
    ContinuousOn (potentialPhi M) {b : B → G → ℝ | ∀ i j, 0 ≤ b i j} :=
  (continuous_potentialPhi M).continuousOn

/-- Proportional-to-valuation bid `j ↦ B_i * a_{ij}` lies in `effectiveBidSet M i`. -/
lemma budget_mul_val_mem_effectiveBidSet (M : LinearFisherMarket B G) (i : B) :
    (fun j ↦ M.budget i * M.val i j) ∈ effectiveBidSet M i := by
  rw [mem_effectiveBidSet_iff]
  refine ⟨fun j ↦ mul_nonneg (M.budget_pos i).le (M.val_nonneg i j), ?_, fun j hj ↦ by simp [hj]⟩
  rw [← Finset.mul_sum, M.val_sum_eq_one i, mul_one]

/-- Every player's effective bid set `effectiveBidSet M i` is nonempty. -/
theorem effectiveBidSet_nonempty (M : LinearFisherMarket B G) (i : B) :
    (effectiveBidSet M i).Nonempty :=
  ⟨_, budget_mul_val_mem_effectiveBidSet M i⟩

/-- Every player's feasible bid set `bidSet M i` is nonempty. -/
theorem bidSet_nonempty (M : LinearFisherMarket B G) (i : B) : (bidSet M i).Nonempty :=
  (effectiveBidSet_nonempty M i).mono (effectiveBidSet_subset_bidSet M i)

/-- The effective bid profile space `effectiveBidProfileSet M` is nonempty. -/
theorem effectiveBidProfileSet_nonempty (M : LinearFisherMarket B G) :
    (effectiveBidProfileSet M).Nonempty :=
  ⟨fun i j ↦ M.budget i * M.val i j,
    mem_effectiveBidProfileSet_iff.mpr (budget_mul_val_mem_effectiveBidSet M)⟩

/-- The feasible bid profile space `bidProfileSet M` is nonempty. -/
theorem bidProfileSet_nonempty (M : LinearFisherMarket B G) : (bidProfileSet M).Nonempty :=
  ⟨fun i j ↦ M.budget i * M.val i j, mem_bidProfileSet_iff.mpr fun i ↦
    effectiveBidSet_subset_bidSet M i (budget_mul_val_mem_effectiveBidSet M i)⟩

/-- Convexity of `bidSet M i`. -/
theorem convex_bidSet (M : LinearFisherMarket B G) (i : B) : Convex ℝ (bidSet M i) := by
  intro x hx y hy a c ha hc hac
  rw [mem_bidSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hc (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, ← add_mul, hac, one_mul]

/-- Convexity of `effectiveBidSet M i`. -/
theorem convex_effectiveBidSet (M : LinearFisherMarket B G) (i : B) :
    Convex ℝ (effectiveBidSet M i) := by
  intro x hx y hy a c ha hc hac
  rw [mem_effectiveBidSet_iff] at hx hy ⊢
  have hbid := mem_bidSet_iff.mp (convex_bidSet M i ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ ha hc hac)
  exact ⟨hbid.1, hbid.2, fun j hj ↦ by simp [hx.2.2 j hj, hy.2.2 j hj]⟩

/-- Convexity of `bidProfileSet M`. -/
theorem convex_bidProfileSet (M : LinearFisherMarket B G) : Convex ℝ (bidProfileSet M) :=
  convex_pi fun i _ ↦ convex_bidSet M i

/-- Convexity of `effectiveBidProfileSet M`. -/
theorem convex_effectiveBidProfileSet (M : LinearFisherMarket B G) :
    Convex ℝ (effectiveBidProfileSet M) :=
  convex_pi fun i _ ↦ convex_effectiveBidSet M i

/-- Compactness of `bidSet M i`. -/
theorem isCompact_bidSet (M : LinearFisherMarket B G) (i : B) : IsCompact (bidSet M i) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : G ↦ Set.Icc (0 : ℝ) (M.budget i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (bidSet M i) := by
    rw [bidSet_def]
    have h1 : IsClosed {b_i : G → ℝ | ∀ j, 0 ≤ b_i j} := by
      have heq : {b_i : G → ℝ | ∀ j, 0 ≤ b_i j} = ⋂ j : G, (fun b_i ↦ b_i j) ⁻¹' Set.Ici 0 := by
        ext; simp
      exact heq ▸ isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  refine hbox.of_isClosed_subset hclosed fun b_i hb j _ ↦ ?_
  have hb' := mem_bidSet_iff.mp hb
  exact ⟨hb'.1 j, (Finset.single_le_sum (fun k _ ↦ hb'.1 k) (Finset.mem_univ j)).trans_eq hb'.2⟩

/-- Compactness of `effectiveBidSet M i`. -/
theorem isCompact_effectiveBidSet (M : LinearFisherMarket B G) (i : B) :
    IsCompact (effectiveBidSet M i) := by
  have hsub : effectiveBidSet M i = bidSet M i ∩ {b_i | ∀ j, M.val i j = 0 → b_i j = 0} := by
    ext; simp only [Set.mem_inter_iff, mem_effectiveBidSet_iff, mem_bidSet_iff,
      Set.mem_ofPred_eq]; tauto
  rw [hsub]
  refine (isCompact_bidSet M i).inter_right ?_
  have heq : {b_i : G → ℝ | ∀ j, M.val i j = 0 → b_i j = 0} =
      ⋂ (j : G) (_ : M.val i j = 0), {b_i : G → ℝ | b_i j = 0} := by ext; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply j) continuous_const

/-- Compactness of `bidProfileSet M`. -/
theorem isCompact_bidProfileSet (M : LinearFisherMarket B G) : IsCompact (bidProfileSet M) :=
  isCompact_univ_pi (isCompact_bidSet M)

/-- Compactness of `effectiveBidProfileSet M`. -/
theorem isCompact_effectiveBidProfileSet (M : LinearFisherMarket B G) :
    IsCompact (effectiveBidProfileSet M) :=
  isCompact_univ_pi (isCompact_effectiveBidSet M)

end PotentialAndTopology

/-! ### 2. Strict Concavity and Quantitative Strong Concavity -/

section StrictAndStrongConcavity

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma nonneg_of_deriv_nonpos_Icc {t : ℝ} (ht : t < 1) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc t 1)) (hf1 : f 1 = 0)
    (hderiv : ∀ u ∈ Set.Ioo t 1, HasDerivAt f (f' u) u)
    (hnonpos : ∀ u ∈ Set.Ioo t 1, f' u ≤ 0) : 0 ≤ f t := by
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' ht hcont hderiv
  rw [hf1, zero_sub, neg_div] at hsl
  have hdiv : 0 ≤ f t / (1 - t) := neg_nonpos.mp (hsl ▸ hnonpos c hc)
  exact ((div_nonneg_iff.mp hdiv).resolve_right
    fun hp ↦ absurd hp.2 (not_le_of_gt (sub_pos.mpr ht))).1

/-- Scalar Bregman lower bound for `u ↦ u + Real.negMulLog u`: for `0 ≤ x` and `0 < y`,
`(y - x) ^ 2 / (2 * max x y) ≤ (y + negMulLog y) - (x + negMulLog x) + log y * (y - x)`. -/
theorem sq_div_two_max_le_negMulLog_bregman {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (y - x) ^ 2 / (2 * max x y) ≤
      (y + Real.negMulLog y) - (x + Real.negMulLog x) + Real.log y * (y - x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [max_eq_right hy.le, Real.negMulLog_zero]
    simp only [Real.negMulLog_def, sub_zero, add_zero]
    have hdiv : y ^ 2 / (2 * y) = y / 2 := by field_simp [hy.ne']
    linarith
  · have h_alg : (y + Real.negMulLog y) - (x + Real.negMulLog x) + Real.log y * (y - x) =
        (y - x) + x * (Real.log x - Real.log y) := by simp only [Real.negMulLog_def]; ring
    rw [h_alg]
    have hd_sub : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ (1 - v) ^ 2 / 2) (-(1 - u)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
        convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u) using 1; ring
      convert (hd1.pow 2).div_const 2 using 1; ring
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
      let t : ℝ := x / y
      have ht_pos : 0 < t := div_pos hx_pos hy
      have ht_lt : t < 1 := (div_lt_one hy).mpr hlt
      let h : ℝ → ℝ := fun u ↦ (1 - u) + u * Real.log u - (1 - u) ^ 2 / 2
      have hh_nn : 0 ≤ h t := nonneg_of_deriv_nonpos_Icc ht_lt
        (((continuousOn_const.sub continuousOn_id).add
          Real.continuous_mul_log.continuousOn).sub
          (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2))
        (by simp [h])
        (fun u hu ↦ by
          have hd1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
            convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u) using 1; ring
          have hd2 := (hd1.fun_add (Real.hasDerivAt_mul_log (ht_pos.trans hu.1).ne')).fun_sub
            (hd_sub u)
          exact (by ring : -1 + (Real.log u + 1) - -(1 - u) = Real.log u + (1 - u)) ▸ hd2)
        (fun u hu ↦ by linarith [Real.log_le_sub_one_of_pos (ht_pos.trans hu.1)])
      have hscale : y * h t =
          (y - x) + x * (Real.log x - Real.log y) - (y - x) ^ 2 / (2 * y) := by
        dsimp [h, t]; rw [Real.log_div hx_pos.ne' hy.ne']; field_simp [hy.ne']
      nlinarith [mul_nonneg hy.le hh_nn]
    · rw [max_eq_left hyx]
      rcases eq_or_lt_of_le hyx with rfl | hlt; · simp
      let s : ℝ := y / x
      have hs_pos : 0 < s := div_pos hy hx_pos
      have hs_lt : s < 1 := (div_lt_one hx_pos).mpr hlt
      let k : ℝ → ℝ := fun u ↦ (u - 1) - Real.log u - (1 - u) ^ 2 / 2
      have hk_nn : 0 ≤ k s := nonneg_of_deriv_nonpos_Icc hs_lt
        (((continuousOn_id.sub continuousOn_const).sub
          (Real.continuousOn_log.mono fun u (hu : u ∈ Set.Icc s 1) ↦
            (hs_pos.trans_le hu.1).ne')).sub
          (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2))
        (by simp [k])
        (fun u hu ↦ by
          have hd1 : HasDerivAt (fun v : ℝ ↦ v - 1) 1 u := by
            convert (hasDerivAt_id' u).fun_sub (hasDerivAt_const u (1 : ℝ)) using 1; ring
          have hd2 := (hd1.fun_sub (Real.hasDerivAt_log (hs_pos.trans hu.1).ne')).fun_sub
            (hd_sub u)
          exact (by ring : 1 - u⁻¹ - -(1 - u) = 2 - u - u⁻¹) ▸ hd2)
        (fun u hu ↦ by
          have hc_pos : 0 < u := hs_pos.trans hu.1
          have heq : 2 - u - u⁻¹ = -((1 - u) ^ 2 / u) := by field_simp [hc_pos.ne']; ring
          linarith [div_nonneg (sq_nonneg (1 - u)) hc_pos.le])
      have hscale : x * k s =
          (y - x) + x * (Real.log x - Real.log y) - (y - x) ^ 2 / (2 * x) := by
        dsimp [k, s]; rw [Real.log_div hy.ne' hx_pos.ne']; field_simp [hx_pos.ne']; ring
      nlinarith [mul_nonneg hx_pos.le hk_nn]

/-- Strict concavity of the pre-price associated objective on `{b_i : G → ℝ | ∀ j, 0 ≤ b_i j}`. -/
private lemma strictConcaveOn_prePrice_assoc (M : LinearFisherMarket B G) (i : B) {θ : G → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) :
    StrictConcaveOn ℝ {b_i : G → ℝ | ∀ j, 0 ≤ b_i j}
      (fun b_i ↦ (∑ j, b_i j * Real.log (M.val i j)) +
        ∑ j, ((θ j + b_i j) + Real.negMulLog (θ j + b_i j))) := by
  refine ⟨fun x hx y hy a c ha hc _ j ↦ add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hc (hy j)),
    fun x hx y hy hxy a c ha hc hac ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin1 : a * (∑ j, x j * Real.log (M.val i j)) + c * (∑ j, y j * Real.log (M.val i j)) =
      ∑ j, (a * x j + c * y j) * Real.log (M.val i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin2 : ∀ j, a * (θ j + x j) + c * (θ j + y j) = θ j + (a * x j + c * y j) :=
    fun j ↦ by linear_combination θ j * hac
  have hle : ∀ j ∈ Finset.univ,
      a * ((θ j + x j) + Real.negMulLog (θ j + x j)) +
          c * ((θ j + y j) + Real.negMulLog (θ j + y j)) ≤
        (θ j + (a * x j + c * y j)) + Real.negMulLog (θ j + (a * x j + c * y j)) := fun j _ ↦ by
    have hconc := Real.concaveOn_negMulLog.2 (add_nonneg (hθ j) (hx j))
      (add_nonneg (hθ j) (hy j)) ha.le hc.le hac
    simp only [smul_eq_mul, hlin2 j] at hconc; linarith [hlin2 j]
  have hlt :
      a * ((θ j₀ + x j₀) + Real.negMulLog (θ j₀ + x j₀)) +
          c * ((θ j₀ + y j₀) + Real.negMulLog (θ j₀ + y j₀)) <
        (θ j₀ + (a * x j₀ + c * y j₀)) + Real.negMulLog (θ j₀ + (a * x j₀ + c * y j₀)) := by
    have hsconc := Real.strictConcaveOn_negMulLog.2 (add_nonneg (hθ j₀) (hx j₀))
      (add_nonneg (hθ j₀) (hy j₀)) (fun heq ↦ hj₀ (add_left_cancel heq)) ha hc hac
    simp only [smul_eq_mul, hlin2 j₀] at hsconc; linarith [hlin2 j₀]
  have hsum_lt := Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith [hlin1]

/-- Strict concavity of `b_i ↦ associatedUtility M (Function.update b i b_i) i` on the nonnegative
orthant `{b_i : G → ℝ | ∀ j, 0 ≤ b_i j}` whenever all pre-prices `prePrice i b j` are
nonnegative. -/
theorem strictConcaveOn_associatedUtility_nonneg (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ j, 0 ≤ prePrice i b j) :
    StrictConcaveOn ℝ {b_i : G → ℝ | ∀ j, 0 ≤ b_i j}
      (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) := by
  have heq : (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) =
      fun b_i ↦ (∑ j, b_i j * Real.log (M.val i j)) +
        ∑ j, ((prePrice i b j + b_i j) + Real.negMulLog (prePrice i b j + b_i j)) := by
    ext b_i; simp only [associatedUtility_def, Function.update_self, marketPrice_update]
  exact heq ▸ strictConcaveOn_prePrice_assoc M i hθ

/-- Strict concavity of `b_i ↦ associatedUtility M (Function.update b i b_i) i` on `bidSet M i`
when `∀ k j, 0 ≤ b k j`. -/
theorem strictConcaveOn_associatedUtility_bidSet (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} (hb : ∀ k j, 0 ≤ b k j) (i : B) :
    StrictConcaveOn ℝ (bidSet M i)
      (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) :=
  StrictConcaveOn.subset
    (strictConcaveOn_associatedUtility_nonneg M fun j ↦ Finset.sum_nonneg fun k _ ↦ hb k j)
    (fun _ hx ↦ (mem_bidSet_iff.mp hx).1) (convex_bidSet M i)

/-- Strict concavity of `b_i ↦ associatedUtility M (Function.update b i b_i) i` on
`effectiveBidSet M i` when `∀ k j, 0 ≤ b k j`. -/
theorem strictConcaveOn_associatedUtility_effectiveBidSet (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : ∀ k j, 0 ≤ b k j) (i : B) :
    StrictConcaveOn ℝ (effectiveBidSet M i)
      (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) :=
  StrictConcaveOn.subset (strictConcaveOn_associatedUtility_bidSet M hb i)
    (effectiveBidSet_subset_bidSet M i) (convex_effectiveBidSet M i)

/-- Concavity of `potentialPhi M` on `{b | ∀ i j, 0 ≤ b i j}`. -/
theorem concaveOn_potentialPhi_nonneg (M : LinearFisherMarket B G) :
    ConcaveOn ℝ {b : B → G → ℝ | ∀ i j, 0 ≤ b i j} (potentialPhi M) := by
  refine ⟨fun x hx y hy a c ha hc _ i j ↦
      add_nonneg (mul_nonneg ha (hx i j)) (mul_nonneg hc (hy i j)),
    fun x hx y hy a c ha hc hac ↦ ?_⟩
  simp only [potentialPhi_def, marketPrice_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin1 : a * (∑ i, ∑ j, x i j * Real.log (M.val i j)) +
      c * (∑ i, ∑ j, y i j * Real.log (M.val i j)) =
      ∑ i, ∑ j, (a * x i j + c * y i j) * Real.log (M.val i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : a * (∑ j, ((∑ i, x i j) + Real.negMulLog (∑ i, x i j))) +
      c * (∑ j, ((∑ i, y i j) + Real.negMulLog (∑ i, y i j))) ≤
      ∑ j, ((∑ i, (a * x i j + c * y i j)) + Real.negMulLog (∑ i, (a * x i j + c * y i j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsum : ∑ i, (a * x i j + c * y i j) = a * (∑ i, x i j) + c * (∑ i, y i j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    have hx_sum : 0 ≤ ∑ i : B, x i j := Finset.sum_nonneg fun i _ ↦ hx i j
    have hy_sum : 0 ≤ ∑ i : B, y i j := Finset.sum_nonneg fun i _ ↦ hy i j
    have hconc := Real.concaveOn_negMulLog.2 hx_sum hy_sum ha hc hac
    simp only [smul_eq_mul] at hconc; linarith
  linarith [hlin1]

private lemma log_prePrice_term_le {v θ x y a c : ℝ} (hv : 0 ≤ v)
    (hx : 0 < v → 0 < θ + x) (hy : 0 < v → 0 < θ + y) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c = 1) :
    a * (v * Real.log (θ + x)) + c * (v * Real.log (θ + y)) ≤
      v * Real.log (θ + (a * x + c * y)) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos; · simp
  have hlin : θ + (a * x + c * y) = a * (θ + x) + c * (θ + y) := by
    linear_combination θ * hac.symm
  rw [hlin]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (hx hv_pos) (hy hv_pos) ha hc hac
  simp only [smul_eq_mul] at hlog
  linarith [mul_le_mul_of_nonneg_left hlog hv_pos.le]

private lemma log_prePrice_term_lt {v θ x y a c : ℝ} (hv : 0 < v) (hx : 0 < θ + x)
    (hy : 0 < θ + y) (hne : x ≠ y) (ha : 0 < a) (hc : 0 < c) (hac : a + c = 1) :
    a * (v * Real.log (θ + x)) + c * (v * Real.log (θ + y)) <
      v * Real.log (θ + (a * x + c * y)) := by
  have hlin : θ + (a * x + c * y) = a * (θ + x) + c * (θ + y) := by
    linear_combination θ * hac.symm
  rw [hlin]
  have hlog := strictConcaveOn_log_Ioi.2 hx hy (fun h ↦ hne (add_left_cancel h)) ha hc hac
  simp only [smul_eq_mul] at hlog
  linarith [mul_lt_mul_of_pos_left hlog hv]

/-- Concavity of `b_i ↦ logPriceUtility M (Function.update b i b_i) i` on bids where every
positively valued good has strictly positive price. -/
theorem concaveOn_logPriceUtility (M : LinearFisherMarket B G) [DecidableEq B]
    (b : B → G → ℝ) (i : B) :
    ConcaveOn ℝ {b_i : G → ℝ | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j}
      (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i) := by
  refine ⟨fun x hx y hy a c ha hc hac j hj ↦ ?_, fun x hx y hy a c ha hc hac ↦ ?_⟩
  · have hlin : prePrice i b j + (a * x j + c * y j) =
        a * (prePrice i b j + x j) + c * (prePrice i b j + y j) := by
      linear_combination prePrice i b j * hac.symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : c = 1 := by linarith
      simp [hy j hj]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx j hj)) (mul_nonneg hc (hy j hj).le)
  · simp only [logPriceUtility_def, marketPrice_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦
      log_prePrice_term_le (M.val_nonneg i j) (hx j) (hy j) ha hc hac

/-- Strict concavity of `b_i ↦ logPriceUtility M (Function.update b i b_i) i` on
`{b_i : G → ℝ | ∀ j, 0 < prePrice i b j + b_i j}` when `∀ j, 0 < M.val i j`. -/
theorem strictConcaveOn_logPriceUtility_of_pos (M : LinearFisherMarket B G) [DecidableEq B]
    (b : B → G → ℝ) {i : B} (hpos : ∀ j, 0 < M.val i j) :
    StrictConcaveOn ℝ {b_i : G → ℝ | ∀ j, 0 < prePrice i b j + b_i j}
      (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i) := by
  have heq : {b_i : G → ℝ | ∀ j, 0 < prePrice i b j + b_i j} =
      {b_i : G → ℝ | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j} := by
    ext b_i; exact ⟨fun h j _ ↦ h j, fun h j ↦ h j (hpos j)⟩
  refine ⟨heq ▸ (concaveOn_logPriceUtility M b i).1, fun x hx y hy hxy a c ha hc hac ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  simp only [logPriceUtility_def, marketPrice_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum
    (fun j _ ↦ log_prePrice_term_le (M.val_nonneg i j) (fun _ ↦ hx j) (fun _ ↦ hy j)
      ha.le hc.le hac)
    ⟨j₀, Finset.mem_univ j₀, log_prePrice_term_lt (hpos j₀) (hx j₀) (hy j₀) hj₀ ha hc hac⟩

/-- Strict concavity of `b_i ↦ logPriceUtility M (Function.update b i b_i) i` on positive-price
bids in `effectiveBidSet M i`. -/
theorem strictConcaveOn_logPriceUtility_effectiveBidSet (M : LinearFisherMarket B G)
    [DecidableEq B] (b : B → G → ℝ) (i : B) :
    StrictConcaveOn ℝ
      {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j}
      (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i) := by
  refine ⟨(convex_effectiveBidSet M i).inter (concaveOn_logPriceUtility M b i).1,
    fun x hx y hy hxy a c ha hc hac ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  have haj₀ : 0 < M.val i j₀ := by
    rcases eq_or_lt_of_le (M.val_nonneg i j₀) with h0 | hpos
    · exact absurd ((mem_effectiveBidSet_iff.mp hx.1).2.2 j₀ h0.symm |>.trans
        ((mem_effectiveBidSet_iff.mp hy.1).2.2 j₀ h0.symm).symm) hj₀
    · exact hpos
  simp only [logPriceUtility_def, marketPrice_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum
    (fun j _ ↦ log_prePrice_term_le (M.val_nonneg i j) (hx.2 j) (hy.2 j) ha.le hc.le hac)
    ⟨j₀, Finset.mem_univ j₀,
      log_prePrice_term_lt haj₀ (hx.2 j₀ haj₀) (hy.2 j₀ haj₀) hj₀ ha hc hac⟩

end StrictAndStrongConcavity

/-! ### 3. First-Order Variational Characterizations and Simplex Weights -/

section VariationalAndSimplex

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Left-derivative nonnegativity at a right-endpoint maximizer on `(1/2, 1]`. -/
private lemma deriv_nonneg_of_le_at_one {f : ℝ → ℝ} {f' : ℝ}
    (hmax : ∀ t ∈ Set.Ioo (2⁻¹ : ℝ) 1, f t ≤ f 1) (hf' : HasDerivAt f f' 1) :
    0 ≤ f' := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hf').1
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2⁻¹ : ℝ) < 1)] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax t ht)) (sub_nonpos.mpr ht.2.le)

/-- At any maximizer `b_star` of `associatedUtility` on `effectiveBidSet M i` (under nonnegative
pre-prices), every good `j` with `0 < M.val i j` has strictly positive resulting price
`0 < prePrice i b j + b_star j`. -/
theorem pos_price_of_isMaxOn_associatedUtility (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ k, 0 ≤ prePrice i b k)
    {b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hmax : IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
      (effectiveBidSet M i) b_star)
    {j : G} (haj : 0 < M.val i j) :
    0 < prePrice i b j + b_star j := by
  classical
  have hbs := mem_effectiveBidSet_iff.mp hb_star
  by_contra hp_le
  have hp0 : prePrice i b j + b_star j = 0 :=
    le_antisymm (not_lt.mp hp_le) (add_nonneg (hθ j) (hbs.1 j))
  have hθj : prePrice i b j = 0 := le_antisymm (by linarith [hbs.1 j]) (hθ j)
  have hbj : b_star j = 0 := by linarith
  have hex_k : ∃ k, 0 < b_star k := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ k, b_star k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hbs.1 k)
    linarith [hbs.2.1, M.budget_pos i]
  obtain ⟨k, hbk⟩ := hex_k
  have hkj : k ≠ j := fun h ↦ by subst h; linarith
  have hak : 0 < M.val i k := by
    rcases eq_or_lt_of_le (M.val_nonneg i k) with h0 | hpos
    · linarith [hbs.2.2 k h0.symm]
    · exact hpos
  let L : ℝ := Real.log (M.val i j) - Real.log (M.val i k) + Real.log (b_star k / 2)
  let ε : ℝ := min (b_star k / 2) (Real.exp L)
  have hε_pos : 0 < ε := lt_min (half_pos hbk) (Real.exp_pos L)
  have hε_le_half : ε ≤ b_star k / 2 := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp L := min_le_right _ _
  have hlog_ε : Real.log ε ≤ L := (Real.log_le_iff_le_exp hε_pos).mpr hε_le_exp
  let b_eps : G → ℝ := fun l ↦ if l = j then ε else if l = k then b_star k - ε else b_star l
  have hb_eps : b_eps ∈ effectiveBidSet M i := by
    rw [mem_effectiveBidSet_iff]
    refine ⟨fun l ↦ ?_, ?_, fun l hl ↦ ?_⟩
    · dsimp [b_eps]
      split_ifs
      · exact hε_pos.le
      · linarith
      · exact hbs.1 l
    · have hdiff : ∑ l, (b_eps l - b_star l) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase j).erase k, (b_eps l - b_star l) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [b_eps, hlj, hlk]
        rw [hrest]
        simp [b_eps, hkj, hbj]
      rw [Finset.sum_sub_distrib] at hdiff
      linarith [hbs.2.1]
    · have hlj : l ≠ j := fun h ↦ by subst h; linarith
      have hlk : l ≠ k := fun h ↦ by subst h; linarith
      simp [b_eps, hlj, hlk, hbs.2.2 l hl]
  have hle_max : associatedUtility M (Function.update b i b_eps) i ≤
      associatedUtility M (Function.update b i b_star) i := isMaxOn_iff.mp hmax b_eps hb_eps
  let g : ℝ → ℝ := fun u ↦ u + Real.negMulLog u
  have hpk_sub : b_star k / 2 ≤ prePrice i b k + b_star k - ε := by linarith [hθ k]
  have hpk_pos : 0 < prePrice i b k + b_star k - ε := (half_pos hbk).trans_le hpk_sub
  have hbreg := sq_div_two_max_le_negMulLog_bregman (add_nonneg (hθ k) (hbs.1 k)) hpk_pos
  have hk_gain : ε * Real.log (b_star k / 2) ≤
      g (prePrice i b k + (b_star k - ε)) - g (prePrice i b k + b_star k) := by
    have hsq_nn : 0 ≤ (prePrice i b k + b_star k - ε - (prePrice i b k + b_star k)) ^ 2 /
        (2 * max (prePrice i b k + b_star k) (prePrice i b k + b_star k - ε)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (le_max_of_le_right hpk_pos.le))
    have hlog_mono : Real.log (b_star k / 2) ≤ Real.log (prePrice i b k + b_star k - ε) :=
      Real.log_le_log (half_pos hbk) hpk_sub
    have h1 : ε * Real.log (b_star k / 2) ≤ ε * Real.log (prePrice i b k + b_star k - ε) :=
      mul_le_mul_of_nonneg_left hlog_mono hε_pos.le
    have h2 : prePrice i b k + (b_star k - ε) = prePrice i b k + b_star k - ε := by ring
    dsimp [g]
    rw [h2]
    linarith
  have hj_gain : g (prePrice i b j + ε) - g (prePrice i b j + b_star j) =
      ε - ε * Real.log ε := by
    simp [g, hθj, hbj, Real.negMulLog_def]
    ring
  have hdiff_util :
      associatedUtility M (Function.update b i b_eps) i -
          associatedUtility M (Function.update b i b_star) i =
        ε * (Real.log (M.val i j) - Real.log (M.val i k)) +
          (g (prePrice i b j + ε) - g (prePrice i b j + b_star j)) +
          (g (prePrice i b k + (b_star k - ε)) - g (prePrice i b k + b_star k)) := by
    simp only [associatedUtility_def, Function.update_self, marketPrice_update]
    let term : (G → ℝ) → G → ℝ := fun z l ↦ z l * Real.log (M.val i l) + g (prePrice i b l + z l)
    have hsum_eq : ∀ z : G → ℝ,
        (∑ l, z l * Real.log (M.val i l)) +
            ∑ l, ((prePrice i b l + z l) + Real.negMulLog (prePrice i b l + z l)) =
          ∑ l, term z l := fun z ↦ (Finset.sum_add_distrib).symm
    rw [hsum_eq b_eps, hsum_eq b_star, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase j).erase k, (term b_eps l - term b_star l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [term, b_eps, hlj, hlk]
    rw [hrest]
    simp only [term, b_eps, ↓reduceIte, hkj, hbj]
    ring
  have hstrict : 0 < associatedUtility M (Function.update b i b_eps) i -
      associatedUtility M (Function.update b i b_star) i := by
    have hεL : ε * Real.log ε ≤ ε * L := mul_le_mul_of_nonneg_left hlog_ε hε_pos.le
    have h_alg : ε * (Real.log (M.val i j) - Real.log (M.val i k)) + (ε - ε * L) +
        ε * Real.log (b_star k / 2) = ε := by
      dsimp [L]; ring
    linarith [hdiff_util, hj_gain, hk_gain, hεL, h_alg]
  linarith

/-- Decomposition of `associatedUtility` differences on `effectiveBidSet M i` into the first-order
log bang-per-buck linear functional plus nonnegative quadratic price-Bregman terms. -/
private lemma associatedUtility_sub_ge_linear_add_sq (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ j, 0 ≤ prePrice i b j)
    {b_star b'_i : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hp_star : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_star j)
    (hb' : b'_i ∈ effectiveBidSet M i) :
    (∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * (b_star j - b'_i j)) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < M.val i j),
          (b_star j - b'_i j) ^ 2 /
            (2 * max (prePrice i b j + b'_i j) (prePrice i b j + b_star j))) ≤
      associatedUtility M (Function.update b i b_star) i -
        associatedUtility M (Function.update b i b'_i) i := by
  have hbs := mem_effectiveBidSet_iff.mp hb_star
  have hb's := mem_effectiveBidSet_iff.mp hb'
  simp only [associatedUtility_def, Function.update_self, marketPrice_update]
  have hfilter :
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < M.val i j),
          (b_star j - b'_i j) ^ 2 /
            (2 * max (prePrice i b j + b'_i j) (prePrice i b j + b_star j)) =
        ∑ j, if 0 < M.val i j then
          (b_star j - b'_i j) ^ 2 /
            (2 * max (prePrice i b j + b'_i j) (prePrice i b j + b_star j)) else 0 := by
    rw [Finset.sum_filter]
  rw [hfilter, ← Finset.sum_add_distrib]
  have hrhs :
      ((∑ j, b_star j * Real.log (M.val i j)) +
          ∑ j, ((prePrice i b j + b_star j) + Real.negMulLog (prePrice i b j + b_star j))) -
        ((∑ j, b'_i j * Real.log (M.val i j)) +
          ∑ j, ((prePrice i b j + b'_i j) + Real.negMulLog (prePrice i b j + b'_i j))) =
        ∑ j, ((b_star j - b'_i j) * Real.log (M.val i j) +
          (((prePrice i b j + b_star j) + Real.negMulLog (prePrice i b j + b_star j)) -
            ((prePrice i b j + b'_i j) + Real.negMulLog (prePrice i b j + b'_i j)))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with haj
  · have hps := hp_star j haj
    have hbreg := sq_div_two_max_le_negMulLog_bregman (add_nonneg (hθ j) (hb's.1 j)) hps
    have hsub : (prePrice i b j + b_star j) - (prePrice i b j + b'_i j) = b_star j - b'_i j := by
      ring
    rw [hsub] at hbreg
    rw [Real.log_div haj.ne' hps.ne']
    linarith
  · have haj0 : M.val i j = 0 := le_antisymm (not_lt.mp haj) (M.val_nonneg i j)
    simp [hbs.2.2 j haj0, hb's.2.2 j haj0]

/-- Directional derivative of `logPriceUtility` along `t ↦ (1 - t) • b'_i + t • b_star` at `1`. -/
private lemma hasDerivAt_logPriceUtility_seg (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} {b_star b'_i : G → ℝ}
    (hp_star : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_star j) :
    HasDerivAt
      (fun t : ℝ ↦ logPriceUtility M (Function.update b i ((1 - t) • b'_i + t • b_star)) i)
      (∑ j, (M.val i j / (prePrice i b j + b_star j)) * (b_star j - b'_i j)) 1 := by
  have hf_eq :
      (fun t : ℝ ↦ logPriceUtility M (Function.update b i ((1 - t) • b'_i + t • b_star)) i) =
        fun t : ℝ ↦ ∑ j, M.val i j *
          Real.log (prePrice i b j + ((1 - t) * b'_i j + t * b_star j)) := by
    ext t
    simp only [logPriceUtility_def, marketPrice_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf_eq]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  rcases eq_or_lt_of_le (M.val_nonneg i j) with haj0 | haj
  · simp only [← haj0, zero_mul, zero_div]
    exact hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · have hd_1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' 1) using 1
      ring
    have haff : HasDerivAt (fun t : ℝ ↦ prePrice i b j + ((1 - t) * b'_i j + t * b_star j))
        (b_star j - b'_i j) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (prePrice i b j)).fun_add
        ((hd_1t.mul_const (b'_i j)).fun_add ((hasDerivAt_id' 1).mul_const (b_star j))) using 1
      ring
    have hval1 : prePrice i b j + ((1 - (1 : ℝ)) * b'_i j + (1 : ℝ) * b_star j) =
        prePrice i b j + b_star j := by ring
    have hlog : HasDerivAt
        (fun t : ℝ ↦ Real.log (prePrice i b j + ((1 - t) * b'_i j + t * b_star j)))
        ((prePrice i b j + b_star j)⁻¹ * (b_star j - b'_i j)) 1 := by
      have hp1 : prePrice i b j + ((1 - (1 : ℝ)) * b'_i j + (1 : ℝ) * b_star j) ≠ 0 := by
        rw [hval1]; exact (hp_star j haj).ne'
      have := (Real.hasDerivAt_log hp1).comp 1 haff
      rwa [hval1] at this
    convert hlog.const_mul (M.val i j) using 1
    ring

/-- First-order variational characterization of maximizers of `logPriceUtility` on positive-price
bids in `effectiveBidSet M i`. -/
theorem isMaxOn_logPriceUtility_iff (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ j, 0 ≤ prePrice i b j)
    {b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hp_star : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_star j) :
    IsMaxOn (fun b_i ↦ logPriceUtility M (Function.update b i b_i) i)
        {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j} b_star ↔
      ∀ b'_i ∈ effectiveBidSet M i,
        ∑ j, (M.val i j / (prePrice i b j + b_star j)) * b'_i j ≤
          ∑ j, (M.val i j / (prePrice i b j + b_star j)) * b_star j := by
  let D := {b_i ∈ effectiveBidSet M i | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j}
  constructor
  · intro hmax b'_i hb'
    let seg : ℝ → G → ℝ := fun t ↦ (1 - t) • b'_i + t • b_star
    have hmax_t : ∀ t ∈ Set.Ioo (2⁻¹ : ℝ) 1,
        logPriceUtility M (Function.update b i (seg t)) i ≤
          logPriceUtility M (Function.update b i (seg 1)) i := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      have hseg_mem : seg t ∈ D := by
        refine ⟨convex_effectiveBidSet M i hb' hb_star h1t ht0 (by ring), fun j hj ↦ ?_⟩
        simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hlin : prePrice i b j + ((1 - t) * b'_i j + t * b_star j) =
            (1 - t) * (prePrice i b j + b'_i j) + t * (prePrice i b j + b_star j) := by ring
        rw [hlin]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg h1t (add_nonneg (hθ j) ((mem_effectiveBidSet_iff.mp hb').1 j)))
          (mul_pos (by linarith [ht.1]) (hp_star j hj))
      have hseg1 : seg 1 = b_star := by ext j; simp [seg]
      rw [hseg1]
      exact isMaxOn_iff.mp hmax (seg t) hseg_mem
    have hnn := deriv_nonneg_of_le_at_one hmax_t (hasDerivAt_logPriceUtility_seg M hp_star)
    simp only [mul_sub, Finset.sum_sub_distrib] at hnn
    linarith
  · intro hlin
    rw [isMaxOn_iff]
    intro b'_i hb'
    let seg : ℝ → G → ℝ := fun t ↦ (1 - t) • b'_i + t • b_star
    let f : ℝ → ℝ := fun t ↦ logPriceUtility M (Function.update b i (seg t)) i
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := by
      refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a c ha hc hac ↦ ?_⟩
      have hseg_aff : seg (a * t₁ + c * t₂) = a • seg t₁ + c • seg t₂ := by
        ext j
        simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination b'_i j * hac.symm
      have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          seg t ∈ {b_i : G → ℝ | ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_i j} :=
        fun t ht ↦ (concaveOn_logPriceUtility M b i).1 hb'.2 hp_star
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have h := (concaveOn_logPriceUtility M b i).2 (hmem t₁ ht₁) (hmem t₂ ht₂) ha hc hac
      simpa only [f, smul_eq_mul, hseg_aff] using h
    have hsl := hconc.le_slope_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one (hasDerivAt_logPriceUtility_seg M hp_star)
    rw [slope_def_field, sub_zero, div_one] at hsl
    have h0 : f 0 = logPriceUtility M (Function.update b i b'_i) i := by
      dsimp [f]; congr 2; ext j; simp [seg]
    have h1 : f 1 = logPriceUtility M (Function.update b i b_star) i := by
      dsimp [f]; congr 2; ext j; simp [seg]
    have hnn : 0 ≤ ∑ j, (M.val i j / (prePrice i b j + b_star j)) * (b_star j - b'_i j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [hlin b'_i hb'.1]
    linarith

/-- First-order variational characterization of maximizers of `associatedUtility` on
`effectiveBidSet M i` (including automatic positivity of `prePrice i b j + b_star j` on goods with
`0 < M.val i j`). -/
theorem isMaxOn_associatedUtility_iff (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ j, 0 ≤ prePrice i b j)
    {b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i) :
    IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
        (effectiveBidSet M i) b_star ↔
      (∀ j, 0 < M.val i j → 0 < prePrice i b j + b_star j) ∧
        ∀ b'_i ∈ effectiveBidSet M i,
          ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * b'_i j ≤
            ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * b_star j := by
  constructor
  · intro hmax
    have hp_star : ∀ j, 0 < M.val i j → 0 < prePrice i b j + b_star j :=
      fun j hj ↦ pos_price_of_isMaxOn_associatedUtility M hθ hb_star hmax hj
    refine ⟨hp_star, fun b'_i hb' ↦ ?_⟩
    let seg : ℝ → G → ℝ := fun t ↦ (1 - t) • b'_i + t • b_star
    let f : ℝ → ℝ := fun t ↦ associatedUtility M (Function.update b i (seg t)) i
    have hmax_t : ∀ t ∈ Set.Ioo (2⁻¹ : ℝ) 1, f t ≤ f 1 := by
      intro t ht
      have hseg_mem : seg t ∈ effectiveBidSet M i :=
        convex_effectiveBidSet M i hb' hb_star (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
      have hseg1 : seg 1 = b_star := by ext j; simp [seg]
      dsimp [f]
      rw [hseg1]
      exact isMaxOn_iff.mp hmax (seg t) hseg_mem
    have hf_deriv : HasDerivAt f
        (∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * (b_star j - b'_i j)) 1 := by
      have hf_eq : f = fun t ↦ ∑ j, (((1 - t) * b'_i j + t * b_star j) * Real.log (M.val i j) +
          ((prePrice i b j + ((1 - t) * b'_i j + t * b_star j)) +
            Real.negMulLog (prePrice i b j + ((1 - t) * b'_i j + t * b_star j)))) := by
        ext t
        simp only [f, seg, associatedUtility_def, Function.update_self, marketPrice_update,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      rw [hf_eq]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      rcases eq_or_lt_of_le (M.val_nonneg i j) with haj0 | haj
      · have hbs0 := (mem_effectiveBidSet_iff.mp hb_star).2.2 j haj0.symm
        have hb'0 := (mem_effectiveBidSet_iff.mp hb').2.2 j haj0.symm
        simp only [← haj0, hbs0, hb'0, mul_zero, add_zero, zero_add, Real.log_zero, zero_div,
          sub_self]
        exact hasDerivAt_const (1 : ℝ) (prePrice i b j + Real.negMulLog (prePrice i b j))
      · have hd_1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 1 := by
          convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' 1) using 1
          ring
        have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 - t) * b'_i j + t * b_star j)
            (b_star j - b'_i j) 1 := by
          convert (hd_1t.mul_const (b'_i j)).fun_add ((hasDerivAt_id' 1).mul_const (b_star j))
            using 1
          ring
        have haff : HasDerivAt (fun t : ℝ ↦ prePrice i b j + ((1 - t) * b'_i j + t * b_star j))
            (b_star j - b'_i j) 1 := by
          convert (hasDerivAt_const (1 : ℝ) (prePrice i b j)).fun_add hd_lin using 1
          ring
        have hval1 : prePrice i b j + ((1 - (1 : ℝ)) * b'_i j + (1 : ℝ) * b_star j) =
            prePrice i b j + b_star j := by ring
        have hp1 : prePrice i b j + ((1 - (1 : ℝ)) * b'_i j + (1 : ℝ) * b_star j) ≠ 0 := by
          rw [hval1]; exact (hp_star j haj).ne'
        have hnml : HasDerivAt
            (fun t : ℝ ↦ Real.negMulLog (prePrice i b j + ((1 - t) * b'_i j + t * b_star j)))
            ((-Real.log (prePrice i b j + b_star j) - 1) * (b_star j - b'_i j)) 1 := by
          have := (Real.hasDerivAt_negMulLog hp1).comp 1 haff
          rwa [hval1] at this
        convert (hd_lin.mul_const (Real.log (M.val i j))).fun_add (haff.fun_add hnml) using 1
        rw [Real.log_div haj.ne' (hp_star j haj).ne']
        ring
    have hnn := deriv_nonneg_of_le_at_one hmax_t hf_deriv
    simp only [mul_sub, Finset.sum_sub_distrib] at hnn
    linarith
  · rintro ⟨hp_star, hlin⟩
    rw [isMaxOn_iff]
    intro b'_i hb'
    have hdecomp := associatedUtility_sub_ge_linear_add_sq M hθ hb_star hp_star hb'
    have h1 : 0 ≤ ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) *
        (b_star j - b'_i j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [hlin b'_i hb']
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < M.val i j),
        (b_star j - b'_i j) ^ 2 /
          (2 * max (prePrice i b j + b'_i j) (prePrice i b j + b_star j)) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have haj : 0 < M.val i j := (Finset.mem_filter.mp hj).2
      exact div_nonneg (sq_nonneg _)
        (mul_nonneg zero_le_two (le_max_of_le_right (hp_star j haj).le))
    linarith

/-- Specialization of `isMaxOn_associatedUtility_iff` to `bidSet M i` when `∀ j, 0 < M.val i j`. -/
theorem isMaxOn_associatedUtility_bidSet_iff (M : LinearFisherMarket B G) [DecidableEq B]
    {b : B → G → ℝ} {i : B} (hθ : ∀ j, 0 ≤ prePrice i b j) (hpos : ∀ j, 0 < M.val i j)
    {b_star : G → ℝ} (hb_star : b_star ∈ bidSet M i) :
    IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i) (bidSet M i) b_star ↔
      (∀ j, 0 < prePrice i b j + b_star j) ∧
        ∀ b'_i ∈ bidSet M i,
          ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * b'_i j ≤
            ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) * b_star j := by
  have heq : effectiveBidSet M i = bidSet M i := by
    ext b_i
    simp only [mem_effectiveBidSet_iff, mem_bidSet_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun j hj ↦ absurd hj (hpos j).ne'⟩⟩
  rw [← heq] at hb_star ⊢
  rw [isMaxOn_associatedUtility_iff M hθ hb_star]
  exact ⟨fun ⟨hp, hl⟩ ↦ ⟨fun j ↦ hp j (hpos j), hl⟩,
    fun ⟨hp, hl⟩ ↦ ⟨fun j _ ↦ hp j, hl⟩⟩

/-- Every market price `marketPrice b j` of a profile `b ∈ bidProfileSet M` is bounded above by
`totalBudget M`. -/
lemma marketPrice_le_totalBudget (M : LinearFisherMarket B G) {b : B → G → ℝ}
    (hb : b ∈ bidProfileSet M) (j : G) :
    marketPrice b j ≤ totalBudget M := by
  rw [marketPrice_apply, totalBudget_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hbk := mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb k)
  exact (Finset.single_le_sum (fun l _ ↦ hbk.1 l) (Finset.mem_univ j)).trans_eq hbk.2

/-- Quantitative strong concavity bound at a best response: for `b ∈ effectiveBidProfileSet M` and
maximizer `b_star` of `b_i ↦ associatedUtility M (Function.update b i b_i) i` on
`effectiveBidSet M i`, the utility (and potential) gain is at least
`((2 * totalBudget M)⁻¹) * ∑ j, (b_star j - b i j) ^ 2`. -/
theorem associatedUtility_bestResponse_strongConcave_bound (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) {i : B}
    {b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hmax : IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
      (effectiveBidSet M i) b_star) :
    (2 * totalBudget M)⁻¹ * ∑ j, (b_star j - b i j) ^ 2 ≤
      associatedUtility M (Function.update b i b_star) i - associatedUtility M b i := by
  have hb_bid : b ∈ bidProfileSet M :=
    mem_bidProfileSet_iff.mpr fun k ↦
      effectiveBidSet_subset_bidSet M k (mem_effectiveBidProfileSet_iff.mp hb k)
  have hupd_bid : Function.update b i b_star ∈ bidProfileSet M := by
    rw [mem_bidProfileSet_iff]
    intro k
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact effectiveBidSet_subset_bidSet M k hb_star
    · rw [Function.update_of_ne hki]
      exact mem_bidProfileSet_iff.mp hb_bid k
  have hθ : ∀ j, 0 ≤ prePrice i b j :=
    fun j ↦ Finset.sum_nonneg fun k _ ↦ (mem_effectiveBidSet_iff.mp
      (mem_effectiveBidProfileSet_iff.mp hb k)).1 j
  obtain ⟨hp_star, hlin⟩ := (isMaxOn_associatedUtility_iff M hθ hb_star).mp hmax
  have hbi : b i ∈ effectiveBidSet M i := mem_effectiveBidProfileSet_iff.mp hb i
  have hdecomp := associatedUtility_sub_ge_linear_add_sq M hθ hb_star hp_star hbi
  rw [Function.update_eq_self] at hdecomp
  have hlin_nn : 0 ≤ ∑ j, Real.log (M.val i j / (prePrice i b j + b_star j)) *
      (b_star j - b i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [hlin (b i) hbi]
  have hB_pos : 0 < totalBudget M := by
    have : Nonempty B := ⟨i⟩
    exact totalBudget_pos M
  have hsq_le : (2 * totalBudget M)⁻¹ * ∑ j, (b_star j - b i j) ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < M.val i j),
        (b_star j - b i j) ^ 2 /
          (2 * max (prePrice i b j + b i j) (prePrice i b j + b_star j)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with haj
    · have hp1 : prePrice i b j + b i j ≤ totalBudget M := by
        rw [prePrice_add_bid]; exact marketPrice_le_totalBudget M hb_bid j
      have hp2 : prePrice i b j + b_star j ≤ totalBudget M := by
        rw [← marketPrice_update]; exact marketPrice_le_totalBudget M hupd_bid j
      have hmax_le : max (prePrice i b j + b i j) (prePrice i b j + b_star j) ≤ totalBudget M :=
        max_le hp1 hp2
      have hmax_pos : 0 < max (prePrice i b j + b i j) (prePrice i b j + b_star j) :=
        lt_of_lt_of_le (hp_star j haj) (le_max_right _ _)
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two hmax_pos)
        (mul_le_mul_of_nonneg_left hmax_le zero_le_two)
    · have haj0 : M.val i j = 0 := le_antisymm (not_lt.mp haj) (M.val_nonneg i j)
      have hs0 := (mem_effectiveBidSet_iff.mp hb_star).2.2 j haj0
      have hi0 := (mem_effectiveBidSet_iff.mp hbi).2.2 j haj0
      simp [hs0, hi0]
  linarith

/-- Potential-form corollary of `associatedUtility_bestResponse_strongConcave_bound`. -/
theorem potentialPhi_bestResponse_strongConcave_bound (M : LinearFisherMarket B G)
    [DecidableEq B] {b : B → G → ℝ} (hb : b ∈ effectiveBidProfileSet M) {i : B}
    {b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hmax : IsMaxOn (fun b_i ↦ associatedUtility M (Function.update b i b_i) i)
      (effectiveBidSet M i) b_star) :
    (2 * totalBudget M)⁻¹ * ∑ j, (b_star j - b i j) ^ 2 ≤
      potentialPhi M (Function.update b i b_star) - potentialPhi M b := by
  rw [← associatedUtility_update_sub M b i b_star]
  exact associatedUtility_bestResponse_strongConcave_bound M hb hb_star hmax

/-- Linear maximization on `Convexity.StdSimplex ℝ G` equalizes weights on the maximizer's support:
if `x_star : Convexity.StdSimplex ℝ G` maximizes `x ↦ ∑ j, c j * x.weights j` with value
`α = ∑ j, c j * x_star.weights j`, then `∀ j, c j ≤ α` and
`∀ j, 0 < x_star.weights j → c j = α`. -/
theorem simplex_weights_le_and_eq {c : G → ℝ} {x_star : Convexity.StdSimplex ℝ G}
    (hmax : ∀ x : Convexity.StdSimplex ℝ G,
      ∑ j, c j * x.weights j ≤ ∑ j, c j * x_star.weights j) :
    (∀ j, c j ≤ ∑ k, c k * x_star.weights k) ∧
      (∀ j, 0 < x_star.weights j → c j = ∑ k, c k * x_star.weights k) := by
  set α : ℝ := ∑ k, c k * x_star.weights k
  have hle : ∀ j, c j ≤ α := fun j ↦ by
    have h := hmax (Convexity.StdSimplex.single j)
    simp only [Convexity.StdSimplex.weights_single] at h
    rwa [Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [Finsupp.single_eq_of_ne hkj, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
      Finsupp.single_eq_same, mul_one] at h
  refine ⟨hle, fun j hj ↦ ?_⟩
  by_contra hne
  have hlt : c j < α := lt_of_le_of_ne (hle j) hne
  have hsum_lt : ∑ k, c k * x_star.weights k < ∑ k, α * x_star.weights k :=
    Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (x_star.weights_nonneg k))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right hlt hj⟩
  rw [← Finset.mul_sum, x_star.total_of_fintype, mul_one] at hsum_lt
  exact lt_irrefl α hsum_lt

/-- Effective-bid-simplex weight equalization: if `b_star ∈ effectiveBidSet M i` maximizes
`b_i ↦ ∑ j, c j * b_i j` over `effectiveBidSet M i` with normalized value
`α = (∑ j, c j * b_star j) / M.budget i`, then `c j ≤ α` for every `j` with `0 < M.val i j` and
`c j = α` whenever `0 < b_star j`. -/
theorem effectiveBidSet_weights_le_and_eq (M : LinearFisherMarket B G) {i : B}
    {c b_star : G → ℝ} (hb_star : b_star ∈ effectiveBidSet M i)
    (hmax : ∀ b_i ∈ effectiveBidSet M i, ∑ j, c j * b_i j ≤ ∑ j, c j * b_star j) :
    (∀ j, 0 < M.val i j → c j ≤ (∑ k, c k * b_star k) / M.budget i) ∧
      (∀ j, 0 < b_star j → c j = (∑ k, c k * b_star k) / M.budget i) := by
  classical
  have hbs := mem_effectiveBidSet_iff.mp hb_star
  have hB := M.budget_pos i
  set α : ℝ := (∑ k, c k * b_star k) / M.budget i
  have hα_mul : α * M.budget i = ∑ k, c k * b_star k := div_mul_cancel₀ _ hB.ne'
  have hle : ∀ j, 0 < M.val i j → c j ≤ α := by
    intro j haj
    let ej : G → ℝ := fun k ↦ if k = j then M.budget i else 0
    have hej : ej ∈ effectiveBidSet M i := by
      rw [mem_effectiveBidSet_iff]
      refine ⟨fun k ↦ ?_, by simp [ej], fun k hk ↦ ?_⟩
      · dsimp [ej]
        split_ifs
        · exact hB.le
        · exact le_rfl
      · have hkj : k ≠ j := fun h ↦ by subst h; linarith
        simp [ej, hkj]
    have h := hmax ej hej
    have heval : ∑ k, c k * ej k = c j * M.budget i := by simp [ej]
    rw [heval, ← hα_mul] at h
    exact le_of_mul_le_mul_right h hB
  refine ⟨hle, fun j hj ↦ ?_⟩
  have haj : 0 < M.val i j := by
    rcases eq_or_lt_of_le (M.val_nonneg i j) with h0 | hpos
    · linarith [hbs.2.2 j h0.symm]
    · exact hpos
  by_contra hne
  have hlt : c j < α := lt_of_le_of_ne (hle j haj) hne
  have hterm_le : ∀ k, c k * b_star k ≤ α * b_star k := fun k ↦ by
    rcases eq_or_lt_of_le (M.val_nonneg i k) with h0 | hpos
    · simp [hbs.2.2 k h0.symm]
    · exact mul_le_mul_of_nonneg_right (hle k hpos) (hbs.1 k)
  have hsum_lt : ∑ k, c k * b_star k < ∑ k, α * b_star k :=
    Finset.sum_lt_sum (fun k _ ↦ hterm_le k)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right hlt hj⟩
  rw [← Finset.mul_sum, hbs.2.1, hα_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

end VariationalAndSimplex

end Papers.arxiv_2307_04108
