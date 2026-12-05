module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Yolanda Hinojosa, Victor
   Zavala, "The Waste-to-Biomethane Logistic Problem: A mathematical optimization approach",
   arXiv:2312.01995, https://arxiv.org/abs/2312.01995. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_01995.Reduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Euclidean Parameter Realizations and Non-Vacuity Witness

This module formalizes the planar Euclidean cost and proportional-share parameter formulas used in
the computational study of Víctor Blanco, Yolanda Hinojosa, and Victor Zavala, *The
Waste-to-Biomethane Logistic Problem: A mathematical optimization approach*, `arXiv:2312.01995`
(Sections 4 and 5), constructs an explicit six-stage planar instance verifying joint consistency
of the model constraints and strict set-up cost improvement under Lemma 3.1, and provides a
compiling counterexample illustrating the one-way implication in eq. (11).

## Main declarations

- `planarWasteCost`, `planarDowCost`, `planarFertilizerCost`, `planarLngProfit`: Euclidean
  distance unit transportation cost and inverse-distance LNG profit formulas on
  `EuclideanSpace ℝ (Fin 2)`.
- `proportionalShare`, `proportionalShare_mem_Icc`, `sum_proportionalShare_eq_one`: normalized
  demand and fertilizer share construction $\alpha_\ell = D_\ell / \sum_l D_l$ and
  $R_i = w_i / W$.
- `sampleNetwork`, `sampleMultiInjectionPlan`: concrete non-degenerate six-stage planar
  instance (`Fin 2` sites per echelon) with positive flows across every stage and multiple active
  gas-network injection pipelines.
- `sampleNetwork_feasible`, `sampleNetwork_redirect_strict_setup_saving`: joint feasibility
  certificate and strict set-up cost reduction witness for `FullPlan.redirectInjection`.
- `gpn_lower_bound_not_sufficient_for_share`: counterexample showing that \eqref{flow:2},
  \eqref{flow:q2}, and \eqref{flow:qq} do not imply \eqref{flow:q} when collected waste strictly
  exceeds `p * W`.

## Source correspondence

Compiled source `W2BLP_Arxiv.tex` (`arXiv:2312.01995`):

- Section 4 (lines 486–526) and Section 5 (lines 633–648): `planarWasteCost`, `planarDowCost`,
  `planarFertilizerCost`, `planarLngProfit`, `proportionalShare`, `sampleNetwork`.
- Lemma 3.1 (lines 433–444): `sampleNetwork_redirect_strict_setup_saving`.
- Section 3.3, eq. \eqref{flow:qq} (lines 372–375): `gpn_lower_bound_not_sufficient_for_share`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01995

section PlanarCosts

variable {N P₁ P₂ P₃ C : Type*}

/-- Unit waste transportation cost `scale * dist(locN i, locP₁ j)` in the Euclidean plane
(`scale = 1` in Section 4; `scale = 0.3` in Section 5). -/
noncomputable def planarWasteCost (scale : ℝ)
    (locN : N → EuclideanSpace ℝ (Fin 2)) (locP₁ : P₁ → EuclideanSpace ℝ (Fin 2))
    (i : N) (j : P₁) : ℝ :=
  scale * dist (locN i) (locP₁ j)

/-- Unit dried organic waste (DOW) transportation cost `scale * dist(locP₁ j, locP₂ k)`
(`scale = 1` in Section 4; `scale = 0.15` in Section 5). -/
noncomputable def planarDowCost (scale : ℝ)
    (locP₁ : P₁ → EuclideanSpace ℝ (Fin 2)) (locP₂ : P₂ → EuclideanSpace ℝ (Fin 2))
    (j : P₁) (k : P₂) : ℝ :=
  scale * dist (locP₁ j) (locP₂ k)

/-- Unit digester-solid fertilizer transportation cost `scale * dist(locP₂ j, locN i)`
(`scale = 1` in Section 4; `scale = 0.15` in Section 5). -/
noncomputable def planarFertilizerCost (scale : ℝ)
    (locP₂ : P₂ → EuclideanSpace ℝ (Fin 2)) (locN : N → EuclideanSpace ℝ (Fin 2))
    (j : P₂) (i : N) : ℝ :=
  scale * dist (locP₂ j) (locN i)

/-- Unit LNG transportation profit `c^C_{jℓ} = -maxDistSq / (1 + dist(locP₃ j, locC ℓ))`
(Section 4, equation at line 489). -/
noncomputable def planarLngProfit (maxDistSq : ℝ)
    (locP₃ : P₃ → EuclideanSpace ℝ (Fin 2)) (locC : C → EuclideanSpace ℝ (Fin 2))
    (j : P₃) (ℓ : C) : ℝ :=
  -maxDistSq / (1 + dist (locP₃ j) (locC ℓ))

theorem planarWasteCost_nonneg {scale : ℝ} (hscale : 0 ≤ scale)
    (locN : N → EuclideanSpace ℝ (Fin 2)) (locP₁ : P₁ → EuclideanSpace ℝ (Fin 2))
    (i : N) (j : P₁) :
    0 ≤ planarWasteCost scale locN locP₁ i j :=
  mul_nonneg hscale dist_nonneg

theorem planarDowCost_nonneg {scale : ℝ} (hscale : 0 ≤ scale)
    (locP₁ : P₁ → EuclideanSpace ℝ (Fin 2)) (locP₂ : P₂ → EuclideanSpace ℝ (Fin 2))
    (j : P₁) (k : P₂) :
    0 ≤ planarDowCost scale locP₁ locP₂ j k :=
  mul_nonneg hscale dist_nonneg

theorem planarFertilizerCost_nonneg {scale : ℝ} (hscale : 0 ≤ scale)
    (locP₂ : P₂ → EuclideanSpace ℝ (Fin 2)) (locN : N → EuclideanSpace ℝ (Fin 2))
    (j : P₂) (i : N) :
    0 ≤ planarFertilizerCost scale locP₂ locN j i :=
  mul_nonneg hscale dist_nonneg

theorem planarLngProfit_nonpos {maxDistSq : ℝ} (hmax : 0 ≤ maxDistSq)
    (locP₃ : P₃ → EuclideanSpace ℝ (Fin 2)) (locC : C → EuclideanSpace ℝ (Fin 2))
    (j : P₃) (ℓ : C) :
    planarLngProfit maxDistSq locP₃ locC j ℓ ≤ 0 := by
  unfold planarLngProfit
  have hden : 0 < 1 + dist (locP₃ j) (locC ℓ) := by
    linarith [dist_nonneg (x := locP₃ j) (y := locC ℓ)]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmax) (le_of_lt hden)

/-- Normalized proportional share `v i / ∑ j, v j` used to define `α_ℓ` and `R_i` in Sections 4
and 5 (`Table 1`). -/
noncomputable def proportionalShare {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : ℝ :=
  v i / ∑ j, v j

theorem proportionalShare_mem_Icc {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ j, 0 ≤ v j) (hsum : 0 < ∑ j, v j) (i : ι) :
    proportionalShare v i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (hv i) (le_of_lt hsum), ?_⟩
  rw [proportionalShare, div_le_one hsum]
  exact Finset.single_le_sum (fun j _ ↦ hv j) (Finset.mem_univ i)

theorem sum_proportionalShare_eq_one {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hsum : 0 < ∑ j, v j) :
    ∑ i, proportionalShare v i = 1 := by
  unfold proportionalShare
  rw [← Finset.sum_div, div_self (ne_of_gt hsum)]

end PlanarCosts

section NonVacuityWitness

/-- Two-dimensional point constructor `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then x else y

lemma dist_planePt_zero_left (x : ℝ) :
    dist (planePt 0 0) (planePt x 0) = |x| := by
  rw [EuclideanSpace.dist_eq]
  simp [planePt, Real.sqrt_sq_eq_abs]

/-- Concrete six-stage planar Waste-to-Biomethane Logistic Problem instance on `Fin 2` sites per
echelon with benchmark conversion parameters `δ = 0.8`, `γ₁ = 0.8`, `γ₂ = 0.15`, `β = 0.7`,
`p = 1`, `q = 0.5`, and asymmetric GPN injection costs `g 0 0 = 0.1 < 0.2 = g 0 1`. -/
noncomputable def sampleNetwork :
    LogisticsNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  w := fun _ ↦ 100
  δ := 4 / 5
  γ₁ := 4 / 5
  γ₂ := 3 / 20
  β := 7 / 10
  D := fun _ ↦ 100
  p := 1
  q := 1 / 2
  R := proportionalShare (fun _ : Fin 2 ↦ (100 : ℝ))
  α := proportionalShare (fun _ : Fin 2 ↦ (100 : ℝ))
  f₁ := fun _ ↦ 1
  f₂ := fun _ ↦ 5
  f₃ := fun _ ↦ 1
  h := fun _ _ ↦ 1 / 10
  g := fun j ℓ ↦ (1 / 10) * dist (if j = 0 then planePt 0 0 else planePt 3 0)
    (if ℓ = 0 then planePt 1 0 else planePt 2 0)
  B := 10
  c₁ := planarWasteCost 1 (fun _ ↦ planePt 0 0) (fun _ ↦ planePt 0 0)
  c₂ := planarDowCost 1 (fun _ ↦ planePt 0 0) (fun _ ↦ planePt 0 0)
  cC := planarLngProfit 1 (fun _ ↦ planePt 0 0) (fun _ ↦ planePt 1 0)
  cN := planarFertilizerCost 1 (fun _ ↦ planePt 0 0) (fun _ ↦ planePt 0 0)
  w_nonneg := fun _ ↦ by norm_num
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  γ₁_pos := by norm_num
  γ₁_lt_one := by norm_num
  γ₂_pos := by norm_num
  γ₂_lt_one := by norm_num
  γ_sum_lt_one := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  D_nonneg := fun _ ↦ by norm_num
  p_pos := by norm_num
  p_le_one := by norm_num
  q_pos := by norm_num
  q_le_one := by norm_num
  R_nonneg := fun i ↦ (proportionalShare_mem_Icc (fun _ ↦ by norm_num) (by simp) i).1
  sum_R_le_one := le_of_eq (sum_proportionalShare_eq_one (by simp))
  α_mem_Icc := fun ℓ ↦ proportionalShare_mem_Icc (fun _ ↦ by norm_num) (by simp) ℓ
  sum_α_eq_one := sum_proportionalShare_eq_one (by simp)
  g_nonneg := fun _ _ ↦ mul_nonneg (by norm_num) dist_nonneg
  c₁_nonneg := planarWasteCost_nonneg (by norm_num) _ _
  c₂_nonneg := planarDowCost_nonneg (by norm_num) _ _
  cC_nonpos := planarLngProfit_nonpos (by norm_num) _ _
  cN_nonneg := planarFertilizerCost_nonneg (by norm_num) _ _

/-- Feasible six-stage plan for `sampleNetwork` routing all waste through PT plant `0`, AD plant
`0`, and BL plant `0`, while opening both GPN injection pipelines `(0, 0)` and `(0, 1)` and
splitting injected biomethane (`64` units to injection point `0`, `16` units to injection point `1`,
and `48` units to BL plant `0`). -/
noncomputable def sampleMultiInjectionPlan :
    FullPlan (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  y₁ := fun j ↦ if j = 0 then 1 else 0
  y₂ := fun j ↦ if j = 0 then 1 else 0
  y₃ := fun j ↦ if j = 0 then 1 else 0
  z := fun j k ↦ if j = 0 ∧ k = 0 then 1 else 0
  t := fun j _ ↦ if j = 0 then 1 else 0
  x₁ := fun _ j ↦ if j = 0 then 100 else 0
  x₂ := fun j k ↦ if j = 0 ∧ k = 0 then 160 else 0
  x₃ := fun j k ↦ if j = 0 ∧ k = 0 then 48 else 0
  xI := fun j ℓ ↦ if j = 0 then (if ℓ = 0 then 64 else 16) else 0
  xN := fun j _ ↦ if j = 0 then 12 else 0
  xC := fun j _ ↦ if j = 0 then 84 / 5 else 0

lemma sampleNetwork_totalWaste : sampleNetwork.totalWaste = 200 := by
  simp [LogisticsNetwork.totalWaste_def, sampleNetwork]
  norm_num

lemma sampleNetwork_g_zero_zero : sampleNetwork.g 0 0 = 1 / 10 := by
  simp only [sampleNetwork, ↓reduceIte, dist_planePt_zero_left]
  norm_num

lemma sampleNetwork_g_zero_one : sampleNetwork.g 0 1 = 2 / 10 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [sampleNetwork, ↓reduceIte, h10, dist_planePt_zero_left]
  norm_num

lemma sampleNetwork_setupCost_multi :
    sampleNetwork.setupCost sampleMultiInjectionPlan = 74 / 10 := by
  have h00 : sampleNetwork.g 0 0 = 1 / 10 := sampleNetwork_g_zero_zero
  have h01 : sampleNetwork.g 0 1 = 2 / 10 := sampleNetwork_g_zero_one
  simp only [LogisticsNetwork.setupCost_def, sampleMultiInjectionPlan, Fin.sum_univ_two,
    Fin.isValue, ↓reduceIte, mul_one]
  have hf1 : sampleNetwork.f₁ 0 = 1 := rfl
  have hf2 : sampleNetwork.f₂ 0 = 5 := rfl
  have hf3 : sampleNetwork.f₃ 0 = 1 := rfl
  have hh00 : sampleNetwork.h 0 0 = 1 / 10 := rfl
  rw [hf1, hf2, hf3, hh00, h00, h01]
  norm_num

/-- `sampleMultiInjectionPlan` satisfies every constraint of $(W2BLP)_0$ on `sampleNetwork`,
proving joint intended-domain non-vacuity of the full model. -/
theorem sampleNetwork_feasible :
    sampleNetwork.IsFeasible sampleMultiInjectionPlan := by
  have hW : sampleNetwork.totalWaste = 200 := sampleNetwork_totalWaste
  have hsetup : sampleNetwork.setupCost sampleMultiInjectionPlan = 74 / 10 :=
    sampleNetwork_setupCost_multi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsetup]
    norm_num [sampleNetwork]
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro i
    fin_cases i <;> simp [sampleMultiInjectionPlan, sampleNetwork]
  · rw [hW]
    simp [sampleMultiInjectionPlan, sampleNetwork]
    norm_num
  · simp [sampleMultiInjectionPlan, sampleNetwork]
    norm_num
  · intro ℓ
    fin_cases ℓ <;> (simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num)
  · intro ℓ
    fin_cases ℓ <;>
      simp [sampleMultiInjectionPlan, sampleNetwork, proportionalShare] <;>
      norm_num
  · intro i
    fin_cases i <;>
      simp [sampleMultiInjectionPlan, sampleNetwork, proportionalShare] <;>
      norm_num
  · intro j
    rw [hW]
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j
    rw [hW]
    fin_cases j <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j k
    rw [hW]
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · intro j ℓ
    rw [hW]
    fin_cases j <;> fin_cases ℓ <;> simp [sampleMultiInjectionPlan, sampleNetwork] <;> norm_num
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan]
  · intro j ℓ
    fin_cases j <;> fin_cases ℓ <;> simp [sampleMultiInjectionPlan]
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan]
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan]
  · intro j
    fin_cases j <;> simp [sampleMultiInjectionPlan]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan]
  · intro j ℓ
    fin_cases j <;> fin_cases ℓ <;> simp [sampleMultiInjectionPlan]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sampleMultiInjectionPlan]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [sampleMultiInjectionPlan]
  · intro j ℓ
    fin_cases j <;> fin_cases ℓ <;> simp [sampleMultiInjectionPlan]
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [sampleMultiInjectionPlan]
  · intro j ℓ
    fin_cases j <;> fin_cases ℓ <;> simp [sampleMultiInjectionPlan] <;> norm_num

lemma sampleNetwork_cheapestInjection_zero :
    sampleNetwork.cheapestInjection 0 = 0 := by
  have hle := sampleNetwork.cheapestInjection_le 0 0
  have h00 : sampleNetwork.g 0 0 = 1 / 10 := sampleNetwork_g_zero_zero
  have h01 : sampleNetwork.g 0 1 = 2 / 10 := sampleNetwork_g_zero_one
  rcases Fin.exists_fin_two.mp ⟨sampleNetwork.cheapestInjection 0, rfl⟩ with h0 | h1
  · exact h0
  · rw [h1] at hle
    linarith

lemma sampleNetwork_minInjectionCost_zero :
    sampleNetwork.minInjectionCost 0 = 1 / 10 := by
  rw [LogisticsNetwork.minInjectionCost_def, sampleNetwork_cheapestInjection_zero,
    sampleNetwork_g_zero_zero]

/-- Applying Lemma 3.1's redirection `FullPlan.redirectInjection` at AD plant `0` to
`sampleMultiInjectionPlan` strictly decreases installation set-up cost (`72 / 10 < 74 / 10`)
while preserving feasibility and transportation cost. -/
theorem sampleNetwork_redirect_strict_setup_saving :
    sampleNetwork.setupCost (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0) <
      sampleNetwork.setupCost sampleMultiInjectionPlan := by
  have hmulti : sampleNetwork.setupCost sampleMultiInjectionPlan = 74 / 10 :=
    sampleNetwork_setupCost_multi
  have hmin : sampleNetwork.minInjectionCost 0 = 1 / 10 :=
    sampleNetwork_minInjectionCost_zero
  have hrow0 :
      ∑ ℓ, sampleNetwork.g 0 ℓ *
        (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).t 0 ℓ = 1 / 10 := by
    rw [sampleMultiInjectionPlan.sum_g_mul_redirectInjection_t_self sampleNetwork 0, hmin]
  have hrow1 :
      ∑ ℓ, sampleNetwork.g 1 ℓ *
        (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).t 1 ℓ = 0 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10, sampleMultiInjectionPlan]
  have hred :
      sampleNetwork.setupCost (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0) =
        72 / 10 := by
    rw [LogisticsNetwork.setupCost_def]
    have hy1 : (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).y₁ =
        sampleMultiInjectionPlan.y₁ := rfl
    have hy2 : (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).y₂ =
        sampleMultiInjectionPlan.y₂ := rfl
    have hy3 : (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).y₃ =
        sampleMultiInjectionPlan.y₃ := rfl
    have hz : (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).z =
        sampleMultiInjectionPlan.z := rfl
    rw [hy1, hy2, hy3, hz, Fin.sum_univ_two (fun j ↦ ∑ ℓ, sampleNetwork.g j ℓ *
      (sampleMultiInjectionPlan.redirectInjection sampleNetwork 0).t j ℓ), hrow0, hrow1]
    simp only [sampleMultiInjectionPlan, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_one]
    have hf1 : sampleNetwork.f₁ 0 = 1 := rfl
    have hf2 : sampleNetwork.f₂ 0 = 5 := rfl
    have hf3 : sampleNetwork.f₃ 0 = 1 := rfl
    have hh00 : sampleNetwork.h 0 0 = 1 / 10 := rfl
    rw [hf1, hf2, hf3, hh00]
    norm_num
  linarith

/-- Counterexample showing that \eqref{flow:2}, \eqref{flow:q2}, and \eqref{flow:qq} do not imply
\eqref{flow:q} when total collected waste strictly exceeds `p * W`: on `sampleNetwork` modified
with `p = 1/2`, collecting all `200 > 100 = p * W` units of waste and injecting `32 ≥ 32` units
of biomethane satisfies \eqref{flow:2}, \eqref{flow:q2}, and \eqref{flow:qq}, yet violates
\eqref{flow:q} (`32 < 64 = q * γ₁ * 160`). -/
theorem gpn_lower_bound_not_sufficient_for_share :
    ∃ (net : LogisticsNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (sol : FullPlan (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)),
      (∀ j, ∑ k, sol.x₂ j k = net.δ * ∑ i, sol.x₁ i j) ∧
      (net.p * net.totalWaste ≤ ∑ i, ∑ j, sol.x₁ i j) ∧
      (net.p * net.q * net.δ * net.γ₁ * net.totalWaste ≤ ∑ j, ∑ ℓ, sol.xI j ℓ) ∧
      ¬(net.q * net.γ₁ * ∑ k, ∑ j, sol.x₂ k j ≤ ∑ j, ∑ ℓ, sol.xI j ℓ) := by
  let net : LogisticsNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    { sampleNetwork with
      p := 1 / 2
      p_pos := by norm_num
      p_le_one := by norm_num }
  let sol : FullPlan (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    { sampleMultiInjectionPlan with
      x₃ := fun j k ↦ if j = 0 ∧ k = 0 then 96 else 0
      xI := fun j _ ↦ if j = 0 then 16 else 0 }
  have hW : net.totalWaste = 200 := sampleNetwork_totalWaste
  refine ⟨net, sol, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [sol, net, sampleMultiInjectionPlan, sampleNetwork]; norm_num
  · rw [hW]
    simp [sol, net, sampleMultiInjectionPlan]
    norm_num
  · rw [hW]
    simp [sol, net, sampleNetwork]
    norm_num
  · simp [sol, net, sampleMultiInjectionPlan, sampleNetwork]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2312_01995
