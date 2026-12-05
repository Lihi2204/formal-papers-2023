module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego A. Tejada-Arango, Germán
   Morales-España, Lauren Clisby, Ni Wang, Abel S. Siqueira, Ali Subayu, Laurent Soucasse, Zhi
   Gao, "Tulipa Energy Model: Mathematical Formulation", arXiv:2309.07711,
   https://arxiv.org/abs/2309.07711. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07711.Defs

/-!
# Tulipa Energy Model: Operational, Reserve, Investment, and Optimality Theorems

Formalization of structural consequences, LP-relaxation convexity and bounding, bounded MILP
global attainment, and a coupled multi-sector optimality witness for `Tulipa-formulation.tex`
(Secs. 3.2–4, Eqs. (2)–(8), lines 533–610; `arXiv:2309.07711`, 2023-09-14).

## Main declarations

- **Operational limits (Sec. 3.2, Eqs. (2)–(3))**: `outFlow_between_of_maxProd_minProd`,
  `aggProdMin_le_aggProdMax_of_feasible`, `outFlow_and_reserves_eq_zero_of_unitsOn_zero`,
  `abs_outFlow_le_capBound_mul_unitsOn_of_transport`.
- **Reserves and investment windows (Secs. 3.3–3.4, Eqs. (4)–(7))**:
  `sum_reserve_ge_of_conservative`, `invWindow_card`, `capBound_mul_unitsOn_le_init_add_potCap`,
  `assetWithInvAt_iff_assetWithoutInvAt_of_zero`.
- **Objective, convexity, and LP relaxation bounds (Sec. 4, Eq. (8))**:
  `totalCostLinearMap`, `operationalCost_eq_of_conservative`, `totalCost_nonneg_of_nonneg`,
  `convex_lpFeasibleSet`, `convex_nonnegLPFeasibleSet`, `lpRelax_totalCost_le_milp`,
  `nonnegLPOptimal_le_nonnegMILP`.
- **Bounded finite-dimensional MILP global attainment**: `InBoxBounds`,
  `exists_milpOptimal_of_bounded`, `exists_boxBounds_of_capBound_pos`.
- **Coupled multi-sector witness**: `prodAsset`, `convAsset`, `storAsset`, `consAsset`,
  `coupledNetwork`, `coupledAuxMatrix`, `coupledAuxMatrix_eq`, `isConservativeAgg_coupledAuxMatrix`,
  `coupledGrid`, `coupledParams`, `coupledWitnessVars`, `coupled_witness_params_positive`,
  `coupled_witness_milp_feasible`, `coupled_witness_totalCost`, `coupled_witness_optimal`.

## Source correspondence

Compiled `Tulipa-formulation.tex` (lines 533–610, `arXiv:2309.07711`):
- `\label{sec:operation_limits}` (Eqs. (2)–(3) `\label{eq:max_prod}`).
- `\label{sec:reserve_requirement}` (Eq. (4) `\label{eq:reserve_requirement}`).
- Section 3.4 (Eqs. (5)–(7) `\label{eq:asset_with_investment}`).
- Section 4 (Eq. (8) `\label{eq:ob_total_cost}`).

## Formalization Notes

- Eq. (4) (`\label{eq:reserve_requirement}`, line 565 of `arXiv:2309.07711`) prints `\alpha`
  in the inner temporal sum while binding `a \in \Omega_{ar}`; theorems here follow `ReserveReqAt`
  with asset index `a`.
-/

@[expose] public section

namespace Optimization.Tulipa

/-! ### Operational limit theorems (Sec. 3.2, Eqs. (2)–(3)) -/

section OperationalLimits
variable {Asset Period TimeStep AuxStep Reserve : Type*}

/-- Under `MaxProdAt`, `MinProdAt`, and nonnegative reserves on `upReserves a ∪ downReserves a`,
total outgoing flow is sandwiched between the scaled minimum and maximum production profiles. -/
theorem outFlow_between_of_maxProd_minProd [Fintype Asset] [DecidableEq Reserve]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hmax : MaxProdAt G H C v y a k t) (hmin : MinProdAt G H C v y a k t)
    (hres : ∀ r ∈ H.upReserves a ∪ H.downReserves a, 0 ≤ v.reserve y a r k t) :
    C.capBound a * v.unitsOn y a k t *
        ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p ≤
      ∑ α ∈ G.outAssets a, v.flow y a α k t ∧
    ∑ α ∈ G.outAssets a, v.flow y a α k t ≤
      C.capBound a * v.unitsOn y a k t *
        ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p := by
  have hup := Finset.sum_nonneg fun r hr ↦ hres r (Finset.mem_union_left _ hr)
  have hdown := Finset.sum_nonneg fun r hr ↦ hres r (Finset.mem_union_right _ hr)
  rw [maxProdAt_iff] at hmax; rw [minProdAt_iff] at hmin; exact ⟨by linarith, by linarith⟩

/-- When effective installed capacity `C.capBound a * v.unitsOn y a k t` is strictly positive,
operational feasibility forces the aggregated minimum production profile not to exceed the
aggregated maximum production profile. -/
theorem aggProdMin_le_aggProdMax_of_feasible [Fintype Asset] [DecidableEq Reserve]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hmax : MaxProdAt G H C v y a k t) (hmin : MinProdAt G H C v y a k t)
    (hres : ∀ r ∈ H.upReserves a ∪ H.downReserves a, 0 ≤ v.reserve y a r k t)
    (hpos : 0 < C.capBound a * v.unitsOn y a k t) :
    ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p ≤
      ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p :=
  let ⟨hlo, hhi⟩ := outFlow_between_of_maxProd_minProd hmax hmin hres
  le_of_mul_le_mul_left (hlo.trans hhi) hpos

/-- When `v.unitsOn y a k t = 0`, Eqs. (2)–(3) together with nonnegative reserves force both the
total outgoing flow and every reserve in `upReserves a ∪ downReserves a` to vanish. -/
theorem outFlow_and_reserves_eq_zero_of_unitsOn_zero [Fintype Asset] [DecidableEq Reserve]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hmax : MaxProdAt G H C v y a k t) (hmin : MinProdAt G H C v y a k t)
    (hzero : v.unitsOn y a k t = 0)
    (hres : ∀ r ∈ H.upReserves a ∪ H.downReserves a, 0 ≤ v.reserve y a r k t) :
    ∑ α ∈ G.outAssets a, v.flow y a α k t = 0 ∧
      ∀ r ∈ H.upReserves a ∪ H.downReserves a, v.reserve y a r k t = 0 := by
  have hup := Finset.sum_nonneg fun r hr ↦ hres r (Finset.mem_union_left _ hr)
  have hdown := Finset.sum_nonneg fun r hr ↦ hres r (Finset.mem_union_right _ hr)
  rw [maxProdAt_iff, hzero, mul_zero, zero_mul] at hmax
  rw [minProdAt_iff, hzero, mul_zero, zero_mul] at hmin
  have hup0 : ∑ r ∈ H.upReserves a, v.reserve y a r k t = 0 := by linarith
  have hdown0 : ∑ r ∈ H.downReserves a, v.reserve y a r k t = 0 := by linarith
  refine ⟨by linarith, fun r hr ↦ ?_⟩
  rcases Finset.mem_union.mp hr with hru | hrd
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      hres q (Finset.mem_union_left _ hq)).mp hup0 r hru
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun q hq ↦
      hres q (Finset.mem_union_right _ hq)).mp hdown0 r hrd

/-- For a transport asset without reserve provision (`upReserves a = ∅`, `downReserves a = ∅`),
symmetric bounds `prodMin = -1`, `prodMax = 1`, and conservative `aggAux a` over all auxiliary
steps yield `|∑ α ∈ G.outAssets a, v.flow y a α k t| ≤ C.capBound a * v.unitsOn y a k t`. -/
theorem abs_outFlow_le_capBound_mul_unitsOn_of_transport [Fintype Asset] [Fintype AuxStep]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hmax : MaxProdAt G H C v y a k t) (hmin : MinProdAt G H C v y a k t)
    (hup : H.upReserves a = ∅) (hdown : H.downReserves a = ∅)
    (hpmin : ∀ p, C.prodMin y a k p = -1) (hpmax : ∀ p, C.prodMax y a k p = 1)
    (haux : H.auxSteps = Finset.univ) (hcons : Optimization.IsConservativeAgg (H.aggAux a)) :
    |∑ α ∈ G.outAssets a, v.flow y a α k t| ≤ C.capBound a * v.unitsOn y a k t := by
  have hsub : Optimization.aggColSupport (H.aggAux a) t ⊆ H.auxSteps := by
    rw [haux]; exact Finset.subset_univ _
  have hmax1 : ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p = 1 := by
    have h : ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMax y a k p =
        ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * (1 : AuxStep → ℝ) p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hpmax p, Pi.one_apply]
    rw [h, H.sum_auxActiveAux_eq_aggCol (1 : AuxStep → ℝ) hsub,
      Optimization.aggCol_one_of_isConservativeAgg hcons t]
  have hmin1 : ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p = -1 := by
    have h : ∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * C.prodMin y a k p =
        -(∑ p ∈ H.auxActiveAux a t, H.aggAux a p t * (1 : AuxStep → ℝ) p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hpmin p, Pi.one_apply]; ring
    rw [h, H.sum_auxActiveAux_eq_aggCol (1 : AuxStep → ℝ) hsub,
      Optimization.aggCol_one_of_isConservativeAgg hcons t]
  rw [maxProdAt_iff, hup, Finset.sum_empty, add_zero, hmax1, mul_one] at hmax
  rw [minProdAt_iff, hdown, Finset.sum_empty, sub_zero, hmin1, mul_neg_one] at hmin
  exact abs_le.mpr ⟨hmin, hmax⟩

end OperationalLimits

/-! ### Reserve requirement and investment window theorems (Secs. 3.3–3.4, Eqs. (4)–(7)) -/

section ReservesAndInvestment
variable {Asset Period TimeStep AuxStep Reserve : Type*}

/-- Under `ReserveReqConstraint`, conservative auxiliary aggregation matrices `H.aggAux a`, and
support containment `aggRowSupport (H.aggAux a) p ⊆ H.assetSteps a`, total reserve provision
across all time steps and eligible providers is at least the total reserve requirement. -/
theorem sum_reserve_ge_of_conservative [Fintype TimeStep] [Fintype AuxStep]
    {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {r : Reserve} {k : Period}
    (hreq : ReserveReqConstraint H C v) (hy : y ∈ H.milestoneYears) (hr : r ∈ H.reserves)
    (hk : k ∈ H.periods) (haux : H.auxSteps = Finset.univ)
    (hcons : ∀ a, Optimization.IsConservativeAgg (H.aggAux a))
    (hsupp : ∀ a p, Optimization.aggRowSupport (H.aggAux a) p ⊆ H.assetSteps a) :
    ∑ p : AuxStep, C.reserveReq y r k p ≤
      ∑ a ∈ H.reserveProviders r, ∑ τ : TimeStep, v.reserve y a r k τ := by
  have hstep : ∀ p : AuxStep, C.reserveReq y r k p ≤
      ∑ a ∈ H.reserveProviders r, Optimization.aggRow (H.aggAux a) (v.reserve y a r k) p := fun p ↦
    ((reserveReqAt_iff H C v y r k p).mp
      (hreq y hy r hr k hk p (by rw [haux]; exact Finset.mem_univ p))).trans_eq
      (Finset.sum_congr rfl fun a _ ↦
        H.sum_auxActiveSteps_eq_aggRow (v.reserve y a r k) (hsupp a p))
  calc ∑ p : AuxStep, C.reserveReq y r k p
      ≤ ∑ p : AuxStep, ∑ a ∈ H.reserveProviders r,
          Optimization.aggRow (H.aggAux a) (v.reserve y a r k) p :=
        Finset.sum_le_sum fun p _ ↦ hstep p
    _ = ∑ a ∈ H.reserveProviders r, ∑ p : AuxStep,
          Optimization.aggRow (H.aggAux a) (v.reserve y a r k) p := Finset.sum_comm
    _ = ∑ a ∈ H.reserveProviders r, ∑ τ : TimeStep, v.reserve y a r k τ :=
        Finset.sum_congr rfl fun a _ ↦
          Optimization.sum_aggRow_eq_sum_of_isConservativeAgg (hcons a) (v.reserve y a r k)

/-- Exact cardinality of the cumulative investment lookback window `invWindow y lt`. -/
theorem invWindow_card (y lt : ℕ) :
    (invWindow y lt).card = if lt = 0 then 0 else min lt (y + 1) := by
  rw [invWindow_eq_Icc_sub, Nat.card_Icc]; split_ifs <;> omega

/-- Combining `AssetWithInvAt` (Eq. (5)) and `InvPotentialAt` (Eq. (6)) when `0 ≤ C.capBound a`
bounds active capacity by initial capacity plus investment potential. -/
theorem capBound_mul_unitsOn_le_init_add_potCap
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hwith : AssetWithInvAt C v y a k t) (hpot : InvPotentialAt C v y a)
    (hcap : 0 ≤ C.capBound a) :
    C.capBound a * v.unitsOn y a k t ≤ C.capBound a * C.initUnits y a + C.potCap y a := by
  rw [assetWithInvAt_iff] at hwith; rw [invPotentialAt_iff] at hpot
  have hmul := mul_le_mul_of_nonneg_left hwith hcap; linarith

/-- When all investments in `invWindow y (C.lifetime a)` vanish, Eq. (5) reduces to Eq. (7). -/
theorem assetWithInvAt_iff_assetWithoutInvAt_of_zero
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} {y : ℕ} {a : Asset} {k : Period}
    {t : TimeStep} (hzero : ∀ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a = 0) :
    AssetWithInvAt C v y a k t ↔ AssetWithoutInvAt C v y a k t := by
  rw [assetWithInvAt_iff, assetWithoutInvAt_iff, Finset.sum_eq_zero hzero, add_zero]

end ReservesAndInvestment

/-! ### Objective function, convexity, and LP relaxation bounds (Sec. 4, Eq. (8)) -/

section ObjectiveAndConvexity
variable {Asset Period TimeStep AuxStep Reserve : Type*}

/-- Discounted total cost `totalCost G H C` bundled as an `ℝ`-linear functional on
`DispatchVars`. -/
noncomputable def totalCostLinearMap [Fintype Asset] (G : AssetNetwork Asset)
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve) :
    DispatchVars Asset Period TimeStep Reserve →ₗ[ℝ] ℝ where
  toFun := totalCost G H C; map_add' := totalCost_add G H C; map_smul' _ _ := by simp

lemma totalCostLinearMap_def [Fintype Asset] (G : AssetNetwork Asset)
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve) (C : AssetParameters Asset Period
      TimeStep AuxStep Reserve) : (totalCostLinearMap G H C : DispatchVars Asset Period TimeStep
      Reserve → ℝ) = totalCost G H C := rfl

@[simp, grind =]
lemma totalCostLinearMap_apply [Fintype Asset] (G : AssetNetwork Asset)
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve) (C : AssetParameters Asset Period
      TimeStep AuxStep Reserve) (v : DispatchVars Asset Period TimeStep Reserve) :
    totalCostLinearMap G H C v = totalCost G H C v := rfl

/-- When `H.baseSteps = Finset.univ`, every `H.aggBase α` is conservative, and row supports lie
in `H.assetSteps α`, the temporal mapping matrices telescope out of `operationalCost`. -/
theorem operationalCost_eq_of_conservative [Fintype Asset] [Fintype TimeStep]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    (v : DispatchVars Asset Period TimeStep Reserve) (hbase : H.baseSteps = Finset.univ)
    (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggBase α))
    (hsupp : ∀ α t, Optimization.aggRowSupport (H.aggBase α) t ⊆ H.assetSteps α) :
    operationalCost G H C v =
      ∑ y ∈ H.milestoneYears, (1 / (1 + C.interestRate) ^ y) * C.yearWeight y *
        ∑ a : Asset, C.varOpCost y a * ∑ α ∈ G.outAssets a, ∑ k ∈ H.periods,
          C.periodWeight y k * ∑ τ : TimeStep, v.flow y a α k τ := by
  rw [operationalCost_def, hbase]; refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have hrow : ∀ t : TimeStep, ∑ τ ∈ H.baseActiveSteps α t, H.aggBase α t τ * v.flow y a α k τ =
      Optimization.aggRow (H.aggBase α) (v.flow y a α k) t :=
    fun t ↦ H.sum_baseActiveSteps_eq_aggRow (v.flow y a α k) (hsupp α t)
  simp_rw [hrow]; exact Optimization.sum_aggRow_eq_sum_of_isConservativeAgg (hcons α) _

/-- Nonnegativity of `totalCost` under `-1 < C.interestRate`, nonnegative weights/costs/capacities,
`C.salvageVal ≤ C.invCost`, nonnegative flows/investments, and entrywise nonnegative `aggBase`. -/
theorem totalCost_nonneg_of_nonneg [Fintype Asset]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v : DispatchVars Asset Period TimeStep Reserve} (hir : -1 < C.interestRate)
    (hyw : ∀ y ∈ H.milestoneYears, 0 ≤ C.yearWeight y)
    (hpw : ∀ y ∈ H.milestoneYears, ∀ k ∈ H.periods, 0 ≤ C.periodWeight y k)
    (hvop : ∀ y ∈ H.milestoneYears, ∀ a : Asset, 0 ≤ C.varOpCost y a)
    (hcap : ∀ a ∈ G.investable, 0 ≤ C.capBound a)
    (hinv : ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, C.salvageVal y a ≤ C.invCost y a)
    (hflow : ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ α ∈ G.outAssets a, ∀ k ∈ H.periods,
      ∀ τ ∈ H.assetSteps α, 0 ≤ v.flow y a α k τ)
    (huinv : ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable, 0 ≤ v.unitsInv y a)
    (hagg : ∀ α t τ, 0 ≤ H.aggBase α t τ) : 0 ≤ totalCost G H C v := by
  have hir_pos : 0 < 1 + C.interestRate := by linarith
  have hdisc : ∀ y : ℕ, 0 ≤ (1 : ℝ) / (1 + C.interestRate) ^ y := fun y ↦ by positivity
  rw [totalCost_def]; refine add_nonneg ?_ ?_
  · rw [investmentCost_def]; exact Finset.sum_nonneg fun y hy ↦ Finset.sum_nonneg fun a ha ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hdisc y) (sub_nonneg.mpr (hinv y hy a ha))) (hcap a ha))
        (huinv y hy a ha)
  · rw [operationalCost_def]; exact Finset.sum_nonneg fun y hy ↦ mul_nonneg (mul_nonneg
      (hdisc y) (hyw y hy)) (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hvop y hy a)
        (Finset.sum_nonneg fun α hα ↦ Finset.sum_nonneg fun k hk ↦ mul_nonneg (hpw y hy k hk)
          (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun τ hτ ↦ mul_nonneg (hagg α t τ)
            (hflow y hy a α hα k hk τ ((H.mem_baseActiveSteps_iff α t τ).mp hτ).1))))

private lemma assetBalanceLHS_convex_comb [Fintype Asset]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period)
    (p : AuxStep) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) :
    assetBalanceLHS G H C (c₁ • v₁ + c₂ • v₂) y a k p =
      c₁ * assetBalanceLHS G H C v₁ y a k p + c₂ * assetBalanceLHS G H C v₂ y a k p := by
  simp only [assetBalanceLHS_def, DispatchVars.add_flow, DispatchVars.smul_flow,
    DispatchVars.add_storage, DispatchVars.smul_storage]
  have hflow : (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ *
      (c₁ * v₁.flow y α a k τ + c₂ * v₂.flow y α a k τ)) = c₁ * (∑ α ∈ G.inAssets a,
      ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v₁.flow y α a k τ) + c₂ * (∑ α ∈ G.inAssets a,
      ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v₂.flow y α a k τ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod : (@ite ℝ (a ∈ G.production) (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
      H.aggAux a p τ * C.production y a k τ) 0) = c₁ * (@ite ℝ (a ∈ G.production)
      (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * C.production y a k τ) 0) + c₂ * (@ite ℝ (a ∈ G.production)
      (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * C.production y a k τ) 0) := by rw [← add_mul, hc, one_mul]
  have hstor : (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
      H.aggAux a p τ * ((c₁ * v₁.storage y a k τ + c₂ * v₂.storage y a k τ) - (c₁ *
        v₁.storage y a k (H.prevStep τ) + c₂ * v₂.storage y a k (H.prevStep τ)) +
        C.inflow y a k τ)) 0) = c₁ * (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * (v₁.storage y a k τ -
        v₁.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) + c₂ * (@ite ℝ (a ∈ G.storage)
      (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
        (v₂.storage y a k τ - v₂.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) := by
    by_cases hs : a ∈ G.storage <;> simp only [hs, ↓reduceIte]
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hcI : C.inflow y a k τ = (c₁ + c₂) * C.inflow y a k τ := by rw [hc, one_mul]
      (conv_lhs => rw [hcI]); ring
    · ring
  (conv_lhs => rw [hflow, hprod, hstor]); ring

private lemma assetBalanceRHS_convex_comb [Fintype Asset]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v₁ v₂ : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period)
    (p : AuxStep) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) :
    assetBalanceRHS G H C (c₁ • v₁ + c₂ • v₂) y a k p =
      c₁ * assetBalanceRHS G H C v₁ y a k p + c₂ * assetBalanceRHS G H C v₂ y a k p := by
  simp only [assetBalanceRHS_def, DispatchVars.add_flow, DispatchVars.smul_flow]
  have hflow : (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ *
      ((c₁ * v₁.flow y a α k τ + c₂ * v₂.flow y a α k τ) / C.efficiency a α)) = c₁ *
      (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * (v₁.flow y a α k τ /
      C.efficiency a α)) + c₂ * (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v₂.flow y a α k τ / C.efficiency a α)) := by
    simp_rw [add_div, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcons : (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
      H.aggAux a p τ * C.demand y a k τ) 0) = c₁ * (@ite ℝ (a ∈ G.consumption)
      (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * C.demand y a k τ) 0) + c₂ * (@ite ℝ (a ∈ G.consumption)
      (Classical.propDecidable _) (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * C.demand y a k τ) 0) := by rw [← add_mul, hc, one_mul]
  (conv_lhs => rw [hflow, hcons]); ring

/-- The continuous LP relaxation feasible region `{v | IsLPFeasible G H C v}` is convex over `ℝ`.
-/
theorem convex_lpFeasibleSet [Fintype Asset]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve) :
    Convex ℝ {v : DispatchVars Asset Period TimeStep Reserve | IsLPFeasible G H C v} := by
  intro v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hsum
  have hconst : ∀ x : ℝ, x = c₁ * x + c₂ * x := fun x ↦ by rw [← add_mul, hsum, one_mul]
  rw [Set.mem_ofPred_eq, isLPFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy a ha k hk p hp
    rw [assetBalanceAt_iff, assetBalanceLHS_convex_comb G H C v₁ v₂ y a k p hsum,
      assetBalanceRHS_convex_comb G H C v₁ v₂ y a k p hsum]
    exact BalanceSense.rel_add (BalanceSense.rel_smul_nonneg hc₁ ((assetBalanceAt_iff G H C v₁ y a
      k p).mp ((assetBalanceConstraint_iff G H C v₁).mp hv₁.assetBalance y hy a ha k hk p hp)))
      (BalanceSense.rel_smul_nonneg hc₂ ((assetBalanceAt_iff G H C v₂ y a k p).mp
        ((assetBalanceConstraint_iff G H C v₂).mp hv₂.assetBalance y hy a ha k hk p hp)))
  · intro y hy a k hk t ht
    have h₁ := mul_le_mul_of_nonneg_left ((maxProdAt_iff G H C v₁ y a k t).mp
      ((maxProdConstraint_iff G H C v₁).mp hv₁.maxProd y hy a k hk t ht)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((maxProdAt_iff G H C v₂ y a k t).mp
      ((maxProdConstraint_iff G H C v₂).mp hv₂.maxProd y hy a k hk t ht)) hc₂
    rw [maxProdAt_iff]; simp only [DispatchVars.add_flow, DispatchVars.smul_flow,
      DispatchVars.add_reserve, DispatchVars.smul_reserve, DispatchVars.add_unitsOn,
      DispatchVars.smul_unitsOn]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  · intro y hy a k hk t ht
    have h₁ := mul_le_mul_of_nonneg_left ((minProdAt_iff G H C v₁ y a k t).mp
      ((minProdConstraint_iff G H C v₁).mp hv₁.minProd y hy a k hk t ht)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((minProdAt_iff G H C v₂ y a k t).mp
      ((minProdConstraint_iff G H C v₂).mp hv₂.minProd y hy a k hk t ht)) hc₂
    rw [minProdAt_iff]; simp only [DispatchVars.add_flow, DispatchVars.smul_flow,
      DispatchVars.add_reserve, DispatchVars.smul_reserve, DispatchVars.add_unitsOn,
      DispatchVars.smul_unitsOn]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  · intro y hy r hr k hk p hp
    have h₁ := mul_le_mul_of_nonneg_left ((reserveReqAt_iff H C v₁ y r k p).mp
      ((reserveReqConstraint_iff H C v₁).mp hv₁.reserveReq y hy r hr k hk p hp)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((reserveReqAt_iff H C v₂ y r k p).mp
      ((reserveReqConstraint_iff H C v₂).mp hv₂.reserveReq y hy r hr k hk p hp)) hc₂
    rw [reserveReqAt_iff]; simp only [DispatchVars.add_reserve, DispatchVars.smul_reserve]
    have hrhs : (∑ a ∈ H.reserveProviders r, ∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * (c₁ * v₁.reserve y a r k τ + c₂ * v₂.reserve y a r k τ)) =
        c₁ * (∑ a ∈ H.reserveProviders r, ∑ τ ∈ H.auxActiveSteps a p,
          H.aggAux a p τ * v₁.reserve y a r k τ) + c₂ * (∑ a ∈ H.reserveProviders r,
          ∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * v₂.reserve y a r k τ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcR := hconst (C.reserveReq y r k p); linarith
  · intro y hy a ha k hk t ht
    have h₁ := mul_le_mul_of_nonneg_left ((assetWithInvAt_iff C v₁ y a k t).mp
      ((assetWithInvConstraint_iff G H C v₁).mp hv₁.assetWithInv y hy a ha k hk t ht)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((assetWithInvAt_iff C v₂ y a k t).mp
      ((assetWithInvConstraint_iff G H C v₂).mp hv₂.assetWithInv y hy a ha k hk t ht)) hc₂
    rw [assetWithInvAt_iff]; simp only [DispatchVars.add_unitsOn, DispatchVars.smul_unitsOn,
      DispatchVars.add_unitsInv, DispatchVars.smul_unitsInv]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; have hci := hconst (C.initUnits y a)
    linarith
  · intro y hy a ha
    have h₁ := mul_le_mul_of_nonneg_left ((invPotentialAt_iff C v₁ y a).mp
      ((invPotentialConstraint_iff G H C v₁).mp hv₁.invPotential y hy a ha)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((invPotentialAt_iff C v₂ y a).mp
      ((invPotentialConstraint_iff G H C v₂).mp hv₂.invPotential y hy a ha)) hc₂
    rw [invPotentialAt_iff]; simp only [DispatchVars.add_unitsInv, DispatchVars.smul_unitsInv]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; have hcp := hconst (C.potCap y a); linarith
  · intro y hy a ha k hk t ht
    have h₁ := mul_le_mul_of_nonneg_left ((assetWithoutInvAt_iff C v₁ y a k t).mp
      ((assetWithoutInvConstraint_iff G H C v₁).mp hv₁.assetWithoutInv y hy a ha k hk t ht)) hc₁
    have h₂ := mul_le_mul_of_nonneg_left ((assetWithoutInvAt_iff C v₂ y a k t).mp
      ((assetWithoutInvConstraint_iff G H C v₂).mp hv₂.assetWithoutInv y hy a ha k hk t ht)) hc₂
    rw [assetWithoutInvAt_iff]; simp only [DispatchVars.add_unitsOn, DispatchVars.smul_unitsOn]
    have hci := hconst (C.initUnits y a); linarith
  · intro y a ha
    have h₁ := (zeroInvOutsideInvestable_iff G v₁).mp hv₁.zeroInvOutsideInvestable y a ha
    have h₂ := (zeroInvOutsideInvestable_iff G v₂).mp hv₂.zeroInvOutsideInvestable y a ha
    simp only [DispatchVars.add_unitsInv, DispatchVars.smul_unitsInv, h₁, h₂, mul_zero, add_zero]

/-- The nonnegative LP relaxation feasible region `{v | IsLPFeasible G H C v ∧ IsNonnegDomain v}`
is convex over `ℝ`. -/
theorem convex_nonnegLPFeasibleSet [Fintype Asset] (G : AssetNetwork Asset)
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve) :
    Convex ℝ {v : DispatchVars Asset Period TimeStep Reserve |
      IsLPFeasible G H C v ∧ IsNonnegDomain v} := by
  have hnn : Convex ℝ {v : DispatchVars Asset Period TimeStep Reserve | IsNonnegDomain v} := by
    intro v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ _; rw [Set.mem_ofPred_eq, isNonnegDomain_iff]
    exact ⟨fun y a r k t ↦ add_nonneg (mul_nonneg hc₁ (hv₁.reserve_nonneg y a r k t))
        (mul_nonneg hc₂ (hv₂.reserve_nonneg y a r k t)),
      fun y a k t ↦ add_nonneg (mul_nonneg hc₁ (hv₁.unitsOn_nonneg y a k t))
        (mul_nonneg hc₂ (hv₂.unitsOn_nonneg y a k t)),
      fun y a ↦ add_nonneg (mul_nonneg hc₁ (hv₁.unitsInv_nonneg y a))
        (mul_nonneg hc₂ (hv₂.unitsInv_nonneg y a))⟩
  exact (convex_lpFeasibleSet G H C).inter hnn

/-- Any continuous LP-optimal dispatch bounds the `totalCost` of every MILP-feasible dispatch
from below. -/
theorem lpRelax_totalCost_le_milp [Fintype Asset] {G : AssetNetwork Asset}
    {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {vLP vMILP : DispatchVars Asset Period TimeStep Reserve}
    (hopt : IsLPOptimal G H C vLP) (hmilp : IsMILPFeasible G H C vMILP) :
    totalCost G H C vLP ≤ totalCost G H C vMILP := hopt.le_of_isLPFeasible hmilp.isLPFeasible

/-- Any nonnegative LP-optimal dispatch bounds the `totalCost` of every nonnegative MILP-feasible
dispatch from below. -/
theorem nonnegLPOptimal_le_nonnegMILP [Fintype Asset] {G : AssetNetwork Asset}
    {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {vLP vMILP : DispatchVars Asset Period TimeStep Reserve}
    (hopt : IsNonnegLPOptimal G H C vLP) (hmilp : IsMILPFeasible G H C vMILP)
    (hnn : IsNonnegDomain vMILP) : totalCost G H C vLP ≤ totalCost G H C vMILP :=
  hopt.le_of_isLPFeasible hmilp.isLPFeasible hnn

end ObjectiveAndConvexity

/-! ### Bounded finite-dimensional MILP global attainment -/

section BoundedMILP
variable {Asset Period TimeStep AuxStep Reserve : Type*}

/-- Uniform coordinatewise box bounds on all five families of `DispatchVars` decision variables,
with nonnegativity `0 ≤` built into `reserve`, `unitsOn`, and `unitsInv`. -/
def InBoxBounds (v : DispatchVars Asset Period TimeStep Reserve)
    (fLo fHi rHi sLo sHi uOnHi uInvHi : ℝ) : Prop :=
  (∀ y a α k t, v.flow y a α k t ∈ Set.Icc fLo fHi) ∧ (∀ y a r k t, v.reserve y a r k t ∈
    Set.Icc 0 rHi) ∧ (∀ y a k t, v.storage y a k t ∈ Set.Icc sLo sHi) ∧
    (∀ y a k t, v.unitsOn y a k t ∈ Set.Icc 0 uOnHi) ∧ (∀ y a, v.unitsInv y a ∈ Set.Icc 0 uInvHi)

lemma inBoxBounds_def (v : DispatchVars Asset Period TimeStep Reserve)
    (fLo fHi rHi sLo sHi uOnHi uInvHi : ℝ) : InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi =
      ((∀ y a α k t, v.flow y a α k t ∈ Set.Icc fLo fHi) ∧ (∀ y a r k t, v.reserve y a r k t ∈
        Set.Icc 0 rHi) ∧ (∀ y a k t, v.storage y a k t ∈ Set.Icc sLo sHi) ∧ (∀ y a k t,
        v.unitsOn y a k t ∈ Set.Icc 0 uOnHi) ∧ (∀ y a, v.unitsInv y a ∈ Set.Icc 0 uInvHi)) := rfl

@[simp, grind =] lemma inBoxBounds_iff (v : DispatchVars Asset Period TimeStep Reserve)
    (fLo fHi rHi sLo sHi uOnHi uInvHi : ℝ) : InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi ↔
      (∀ y a α k t, v.flow y a α k t ∈ Set.Icc fLo fHi) ∧ (∀ y a r k t, v.reserve y a r k t ∈
        Set.Icc 0 rHi) ∧ (∀ y a k t, v.storage y a k t ∈ Set.Icc sLo sHi) ∧ (∀ y a k t,
        v.unitsOn y a k t ∈ Set.Icc 0 uOnHi) ∧ (∀ y a, v.unitsInv y a ∈ Set.Icc 0 uInvHi) :=
  Iff.rfl

/-- Every variable tuple in `InBoxBounds` belongs to `IsNonnegDomain`. -/
theorem InBoxBounds.isNonnegDomain {v : DispatchVars Asset Period TimeStep Reserve}
    {fLo fHi rHi sLo sHi uOnHi uInvHi : ℝ} (h : InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi) :
    IsNonnegDomain v := ⟨fun y a r k t ↦ (h.2.1 y a r k t).1,
  fun y a k t ↦ (h.2.2.2.1 y a k t).1, fun y a ↦ (h.2.2.2.2 y a).1⟩

private abbrev HorizonCont (Y : ℕ) (Asset Period TimeStep Reserve : Type*) : Type _ :=
  ((Fin Y × Asset × Asset × Period × TimeStep) → ℝ) ×
    ((Fin Y × Asset × Reserve × Period × TimeStep) → ℝ) × ((Fin Y × Asset × Period × TimeStep) → ℝ)

private abbrev HorizonInt (Y : ℕ) (Asset Period TimeStep : Type*) : Type _ :=
  ((Fin Y × Asset × Period × TimeStep) → ℤ) × ((Fin Y × Asset) → ℤ)

private def spliceHorizon (Y : ℕ) (v₀ : DispatchVars Asset Period TimeStep Reserve)
    (c : HorizonCont Y Asset Period TimeStep Reserve)
    (z : HorizonInt Y Asset Period TimeStep) : DispatchVars Asset Period TimeStep Reserve where
  flow y a α k t := if hy : y < Y then c.1 (⟨y, hy⟩, a, α, k, t) else v₀.flow y a α k t
  reserve y a r k t := if hy : y < Y then c.2.1 (⟨y, hy⟩, a, r, k, t) else v₀.reserve y a r k t
  storage y a k t := if hy : y < Y then c.2.2 (⟨y, hy⟩, a, k, t) else v₀.storage y a k t
  unitsOn y a k t := if hy : y < Y then (z.1 (⟨y, hy⟩, a, k, t) : ℝ) else v₀.unitsOn y a k t
  unitsInv y a := if hy : y < Y then (z.2 (⟨y, hy⟩, a) : ℝ) else v₀.unitsInv y a

private def projectCont (Y : ℕ) (v : DispatchVars Asset Period TimeStep Reserve) :
    HorizonCont Y Asset Period TimeStep Reserve :=
  (fun x ↦ v.flow x.1.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
    fun x ↦ v.reserve x.1.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
    fun x ↦ v.storage x.1.1 x.2.1 x.2.2.1 x.2.2.2)

private noncomputable def projectInt (Y : ℕ) (v : DispatchVars Asset Period TimeStep Reserve) :
    HorizonInt Y Asset Period TimeStep :=
  (fun x ↦ ⌊v.unitsOn x.1.1 x.2.1 x.2.2.1 x.2.2.2⌋, fun x ↦ ⌊v.unitsInv x.1.1 x.2⌋)

private lemma spliceHorizon_project_eq {Y : ℕ} {v₀ v : DispatchVars Asset Period TimeStep Reserve}
    (hv : IsIntegralDispatch v) {y : ℕ} (hy : y < Y) :
    (∀ a α k t, (spliceHorizon Y v₀ (projectCont Y v) (projectInt Y v)).flow y a α k t =
      v.flow y a α k t) ∧ (∀ a r k t, (spliceHorizon Y v₀ (projectCont Y v)
      (projectInt Y v)).reserve y a r k t = v.reserve y a r k t) ∧
    (∀ a k t, (spliceHorizon Y v₀ (projectCont Y v) (projectInt Y v)).storage y a k t =
      v.storage y a k t) ∧ (∀ a k t, (spliceHorizon Y v₀ (projectCont Y v)
      (projectInt Y v)).unitsOn y a k t = v.unitsOn y a k t) ∧
    (∀ a, (spliceHorizon Y v₀ (projectCont Y v) (projectInt Y v)).unitsInv y a =
      v.unitsInv y a) := by
  refine ⟨fun _ _ _ _ ↦ by simp [spliceHorizon, projectCont, hy], fun _ _ _ _ ↦ by
      simp [spliceHorizon, projectCont, hy],
    fun _ _ _ ↦ by simp [spliceHorizon, projectCont, hy], fun a k t ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hv.unitsOn_int y a k t; simp [spliceHorizon, projectInt, hy, ← hm]
  · obtain ⟨m, hm⟩ := hv.unitsInv_int y a; simp [spliceHorizon, projectInt, hy, ← hm]

private lemma spliceHorizon_totalCost_eq [Fintype Asset] {G : AssetNetwork Asset}
    {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v₀ v : DispatchVars Asset Period TimeStep Reserve} (hv : IsIntegralDispatch v) :
    totalCost G H C (spliceHorizon (H.milestoneYears.sup id + 1) v₀
      (projectCont (H.milestoneYears.sup id + 1) v)
      (projectInt (H.milestoneYears.sup id + 1) v)) = totalCost G H C v := by
  have hy_lt : ∀ y ∈ H.milestoneYears, y < H.milestoneYears.sup id + 1 :=
    fun y hy ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hy)
  rw [totalCost_def, totalCost_def, investmentCost_def, investmentCost_def,
    operationalCost_def, operationalCost_def]; congr 1
  · exact Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun a _ ↦
      by rw [(spliceHorizon_project_eq hv (hy_lt y hy)).2.2.2.2 a]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun τ _ ↦
      by rw [(spliceHorizon_project_eq hv (hy_lt y hy)).1 a α k τ]

private lemma spliceHorizon_isLPFeasible_of_feas [Fintype Asset]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {v₀ v : DispatchVars Asset Period TimeStep Reserve}
    (hv₀ : IsLPFeasible G H C v₀) (hv : IsLPFeasible G H C v) (hint : IsIntegralDispatch v) :
    IsLPFeasible G H C (spliceHorizon (H.milestoneYears.sup id + 1) v₀
      (projectCont (H.milestoneYears.sup id + 1) v)
      (projectInt (H.milestoneYears.sup id + 1) v)) := by
  let Y := H.milestoneYears.sup id + 1
  let w := spliceHorizon Y v₀ (projectCont Y v) (projectInt Y v)
  have hy_lt : ∀ y ∈ H.milestoneYears, y < Y :=
    fun y hy ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hy)
  have hsum_inv : ∀ y ∈ H.milestoneYears, ∀ a : Asset, ∑ ψ ∈ invWindow y (C.lifetime a),
      w.unitsInv ψ a = ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a := fun y hy a ↦
    Finset.sum_congr rfl fun ψ hψ ↦ (spliceHorizon_project_eq hint
      (Nat.lt_of_le_of_lt ((mem_invWindow_iff y _ ψ).mp hψ).2 (hy_lt y hy))).2.2.2.2 a
  rw [isLPFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy a ha k hk p hp
    obtain ⟨hf, _, hs, _, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    have hLHS : assetBalanceLHS G H C w y a k p = assetBalanceLHS G H C v y a k p := by
      rw [assetBalanceLHS_def, assetBalanceLHS_def]; congr 1
      · congr 1; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun τ _ ↦
          by rw [hf α a k τ]
      · split_ifs
        · exact Finset.sum_congr rfl fun τ _ ↦ by rw [hs a k τ, hs a k (H.prevStep τ)]
        · rfl
    have hRHS : assetBalanceRHS G H C w y a k p = assetBalanceRHS G H C v y a k p := by
      rw [assetBalanceRHS_def, assetBalanceRHS_def]; congr 1
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun τ _ ↦ by rw [hf a α k τ]
    rw [assetBalanceAt_iff]; change (G.sense a).rel (assetBalanceLHS G H C w y a k p)
      (assetBalanceRHS G H C w y a k p); rw [hLHS, hRHS]
    exact (assetBalanceAt_iff G H C v y a k p).mp
      ((assetBalanceConstraint_iff G H C v).mp hv.assetBalance y hy a ha k hk p hp)
  · intro y hy a k hk t ht
    obtain ⟨hf, hr, _, hu, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    rw [maxProdAt_iff]; refine le_trans (add_le_add (Finset.sum_congr rfl fun α _ ↦
      hf a α k t).le (Finset.sum_congr rfl fun r _ ↦ hr a r k t).le) ?_
    change _ ≤ C.capBound a * w.unitsOn y a k t * _; rw [hu a k t]
    exact (maxProdAt_iff G H C v y a k t).mp
      ((maxProdConstraint_iff G H C v).mp hv.maxProd y hy a k hk t ht)
  · intro y hy a k hk t ht
    obtain ⟨hf, hr, _, hu, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    rw [minProdAt_iff]; refine le_trans ?_ (sub_le_sub (Finset.sum_congr rfl fun α _ ↦
      hf a α k t).ge (Finset.sum_congr rfl fun r _ ↦ hr a r k t).le)
    change C.capBound a * w.unitsOn y a k t * _ ≤ _; rw [hu a k t]
    exact (minProdAt_iff G H C v y a k t).mp
      ((minProdConstraint_iff G H C v).mp hv.minProd y hy a k hk t ht)
  · intro y hy r hr k hk p hp
    obtain ⟨_, hres, _, _, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    rw [reserveReqAt_iff]; refine ((reserveReqAt_iff H C v y r k p).mp
      ((reserveReqConstraint_iff H C v).mp hv.reserveReq y hy r hr k hk p hp)).trans ?_
    exact Finset.sum_le_sum fun a _ ↦ (Finset.sum_congr rfl fun τ _ ↦ by rw [hres a r k τ]).ge
  · intro y hy a ha k hk t ht
    obtain ⟨_, _, _, hu, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    rw [assetWithInvAt_iff]; change w.unitsOn y a k t ≤ C.initUnits y a + ∑ ψ ∈ _, w.unitsInv ψ a
    rw [hu a k t, hsum_inv y hy a]; exact (assetWithInvAt_iff C v y a k t).mp
      ((assetWithInvConstraint_iff G H C v).mp hv.assetWithInv y hy a ha k hk t ht)
  · intro y hy a ha
    rw [invPotentialAt_iff]; change C.capBound a * ∑ ψ ∈ _, w.unitsInv ψ a ≤ C.potCap y a
    rw [hsum_inv y hy a]; exact (invPotentialAt_iff C v y a).mp
      ((invPotentialConstraint_iff G H C v).mp hv.invPotential y hy a ha)
  · intro y hy a ha k hk t ht
    obtain ⟨_, _, _, hu, _⟩ := spliceHorizon_project_eq (v₀ := v₀) hint (hy_lt y hy)
    rw [assetWithoutInvAt_iff]; change w.unitsOn y a k t ≤ C.initUnits y a; rw [hu a k t]
    exact (assetWithoutInvAt_iff C v y a k t).mp
      ((assetWithoutInvConstraint_iff G H C v).mp hv.assetWithoutInv y hy a ha k hk t ht)
  · intro y a ha
    by_cases hy : y < Y
    · rw [(spliceHorizon_project_eq hint hy).2.2.2.2 a]
      exact (zeroInvOutsideInvestable_iff G v).mp hv.zeroInvOutsideInvestable y a ha
    · change (if hy : y < Y then _ else v₀.unitsInv y a) = 0; simp only [hy, ↓reduceDIte]
      exact (zeroInvOutsideInvestable_iff G v₀).mp hv₀.zeroInvOutsideInvestable y a ha

private lemma continuous_splice_flow {Y : ℕ} (v₀ : DispatchVars Asset Period TimeStep Reserve)
    (z : HorizonInt Y Asset Period TimeStep) (y : ℕ) (a α : Asset) (k : Period) (t : TimeStep) :
    Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
      (spliceHorizon Y v₀ c z).flow y a α k t) := by
  by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;> first
    | exact (continuous_apply ((⟨y, hy⟩ : Fin Y), a, α, k, t)).comp continuous_fst
    | exact continuous_const

private lemma continuous_splice_reserve {Y : ℕ} (v₀ : DispatchVars Asset Period TimeStep Reserve)
    (z : HorizonInt Y Asset Period TimeStep) (y : ℕ) (a : Asset) (r : Reserve) (k : Period)
    (t : TimeStep) : Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
      (spliceHorizon Y v₀ c z).reserve y a r k t) := by
  by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;> first
    | exact (continuous_apply ((⟨y, hy⟩ : Fin Y), a, r, k, t)).comp
        (continuous_fst.comp continuous_snd) | exact continuous_const

private lemma continuous_splice_storage {Y : ℕ} (v₀ : DispatchVars Asset Period TimeStep Reserve)
    (z : HorizonInt Y Asset Period TimeStep) (y : ℕ) (a : Asset) (k : Period) (t : TimeStep) :
    Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
      (spliceHorizon Y v₀ c z).storage y a k t) := by
  by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;> first
    | exact (continuous_apply ((⟨y, hy⟩ : Fin Y), a, k, t)).comp
        (continuous_snd.comp continuous_snd) | exact continuous_const

private lemma isClosed_splice_isLPFeasible [Fintype Asset] {Y : ℕ}
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v₀ : DispatchVars Asset Period TimeStep Reserve) (z : HorizonInt Y Asset Period TimeStep) :
    IsClosed {c : HorizonCont Y Asset Period TimeStep Reserve |
      IsLPFeasible G H C (spliceHorizon Y v₀ c z)} := by
  let S : Set (HorizonCont Y Asset Period TimeStep Reserve) :=
    {c | AssetWithInvConstraint G H C (spliceHorizon Y v₀ c z) ∧
      InvPotentialConstraint G H C (spliceHorizon Y v₀ c z) ∧
      AssetWithoutInvConstraint G H C (spliceHorizon Y v₀ c z) ∧
      ZeroInvOutsideInvestable G (spliceHorizon Y v₀ c z)}
  have heq : {c : HorizonCont Y Asset Period TimeStep Reserve |
        IsLPFeasible G H C (spliceHorizon Y v₀ c z)} =
      (⋂ y ∈ H.milestoneYears, ⋂ a ∈ G.balance, ⋂ k ∈ H.periods, ⋂ p ∈ H.auxSteps,
        {c | AssetBalanceAt G H C (spliceHorizon Y v₀ c z) y a k p}) ∩
      (⋂ y ∈ H.milestoneYears, ⋂ a : Asset, ⋂ k ∈ H.periods, ⋂ t ∈ H.assetSteps a,
        {c | MaxProdAt G H C (spliceHorizon Y v₀ c z) y a k t}) ∩
      (⋂ y ∈ H.milestoneYears, ⋂ a : Asset, ⋂ k ∈ H.periods, ⋂ t ∈ H.assetSteps a,
        {c | MinProdAt G H C (spliceHorizon Y v₀ c z) y a k t}) ∩
      (⋂ y ∈ H.milestoneYears, ⋂ r ∈ H.reserves, ⋂ k ∈ H.periods, ⋂ p ∈ H.auxSteps,
        {c | ReserveReqAt H C (spliceHorizon Y v₀ c z) y r k p}) ∩ S := by
    ext c; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isLPFeasible_iff,
      assetBalanceConstraint_iff, maxProdConstraint_iff, minProdConstraint_iff,
      reserveReqConstraint_iff]; tauto
  have hu : ∀ y a k t, Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
      (spliceHorizon Y v₀ c z).unitsOn y a k t) := fun y a k t ↦ by
    simp only [spliceHorizon]; exact continuous_const
  rw [heq]; refine ((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_)
  · refine isClosed_biInter fun y _ ↦ isClosed_biInter fun a _ ↦ isClosed_biInter fun k _ ↦
      isClosed_biInter fun p _ ↦ ?_
    have hLHS : Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
        assetBalanceLHS G H C (spliceHorizon Y v₀ c z) y a k p) := by
      simp_rw [assetBalanceLHS_def]
      refine ((continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun τ _ ↦ Continuous.mul
        continuous_const (continuous_splice_flow v₀ z y α a k τ)).add continuous_const).add ?_
      by_cases hs : a ∈ G.storage <;> simp only [hs, ↓reduceIte]
      · exact continuous_finsetSum _ fun τ _ ↦ Continuous.mul continuous_const
          (((continuous_splice_storage v₀ z y a k τ).sub
            (continuous_splice_storage v₀ z y a k (H.prevStep τ))).add continuous_const)
      · exact continuous_const
    have hRHS : Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
        assetBalanceRHS G H C (spliceHorizon Y v₀ c z) y a k p) := by
      simp_rw [assetBalanceRHS_def]
      exact (continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun τ _ ↦ Continuous.mul
        continuous_const ((continuous_splice_flow v₀ z y a α k τ).div_const _)).add continuous_const
    simp only [assetBalanceAt_iff]; cases G.sense a
    · simp only [BalanceSense.rel_eq]; exact isClosed_eq hLHS hRHS
    · simp only [BalanceSense.rel_ge]; exact isClosed_le hRHS hLHS
    · simp only [BalanceSense.rel_le]; exact isClosed_le hLHS hRHS
  · refine isClosed_biInter fun y _ ↦ isClosed_iInter fun a ↦ isClosed_biInter fun k _ ↦
      isClosed_biInter fun t _ ↦ ?_; simp only [maxProdAt_iff]
    exact isClosed_le ((continuous_finsetSum _ fun α _ ↦ continuous_splice_flow v₀ z y a α k t).add
      (continuous_finsetSum _ fun r _ ↦ continuous_splice_reserve v₀ z y a r k t))
      ((continuous_const.mul (hu y a k t)).mul continuous_const)
  · refine isClosed_biInter fun y _ ↦ isClosed_iInter fun a ↦ isClosed_biInter fun k _ ↦
      isClosed_biInter fun t _ ↦ ?_; simp only [minProdAt_iff]
    exact isClosed_le ((continuous_const.mul (hu y a k t)).mul continuous_const)
      ((continuous_finsetSum _ fun α _ ↦ continuous_splice_flow v₀ z y a α k t).sub
        (continuous_finsetSum _ fun r _ ↦ continuous_splice_reserve v₀ z y a r k t))
  · refine isClosed_biInter fun y _ ↦ isClosed_biInter fun r _ ↦ isClosed_biInter fun k _ ↦
      isClosed_biInter fun p _ ↦ ?_; simp only [reserveReqAt_iff]
    exact isClosed_le continuous_const (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _
      fun τ _ ↦ Continuous.mul continuous_const (continuous_splice_reserve v₀ z y a r k τ))
  · let w0 := spliceHorizon Y v₀ (0 : HorizonCont Y Asset Period TimeStep Reserve) z
    let Q : Prop := AssetWithInvConstraint G H C w0 ∧ InvPotentialConstraint G H C w0 ∧
      AssetWithoutInvConstraint G H C w0 ∧ ZeroInvOutsideInvestable G w0
    have hQ : ∀ c, c ∈ S ↔ Q := fun c ↦ by simp only [S, Set.mem_ofPred_eq, Q, w0,
      assetWithInvConstraint_iff, invPotentialConstraint_iff, assetWithoutInvConstraint_iff,
      zeroInvOutsideInvestable_iff, assetWithInvAt_iff, invPotentialAt_iff, assetWithoutInvAt_iff,
      spliceHorizon]
    by_cases hP : Q
    · have hset : S = Set.univ := Set.ext fun c ↦ by
        simp only [Set.mem_univ, iff_true]; exact (hQ c).mpr hP
      rw [hset]; exact isClosed_univ
    · have hset : S = ∅ := Set.ext fun c ↦ by
        simp only [Set.mem_empty_iff_false, iff_false]; exact mt (hQ c).mp hP
      rw [hset]; exact isClosed_empty

private lemma isCompact_pi_Icc {ι : Type*} (lo hi : ℝ) :
    IsCompact {f : ι → ℝ | ∀ i, f i ∈ Set.Icc lo hi} := by
  rw [show {f : ι → ℝ | ∀ i, f i ∈ Set.Icc lo hi} = Set.pi Set.univ fun _ ↦ Set.Icc lo hi by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma finite_pi_Icc_int {ι : Type*} [Finite ι] (u : ℝ) :
    {f : ι → ℤ | ∀ i, (f i : ℝ) ∈ Set.Icc 0 u}.Finite := by
  have hbox : {m : ℤ | (m : ℝ) ∈ Set.Icc 0 u}.Finite :=
    (Finset.Icc (0 : ℤ) ⌊u⌋).finite_toSet.subset fun m hm ↦
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by exact_mod_cast hm.1, Int.le_floor.mpr hm.2⟩)
  exact Set.Finite.pi' fun (_ : ι) ↦ hbox

/-- **Global MILP attainment under box bounds**: over finite asset, period, and time-step types,
any nonempty box-bounded MILP feasible region attains a global minimum of `totalCost`. -/
theorem exists_milpOptimal_of_bounded
    [Fintype Asset] [Finite Period] [Finite TimeStep]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    {C : AssetParameters Asset Period TimeStep AuxStep Reserve}
    {fLo fHi rHi sLo sHi uOnHi uInvHi : ℝ}
    (hne : ({v : DispatchVars Asset Period TimeStep Reserve |
      IsMILPFeasible G H C v ∧ InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi}).Nonempty) :
    ∃ vStar, IsMILPFeasible G H C vStar ∧ InBoxBounds vStar fLo fHi rHi sLo sHi uOnHi uInvHi ∧
      IsMinOn (totalCost G H C)
        {v | IsMILPFeasible G H C v ∧ InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi} vStar := by
  classical
  obtain ⟨v₀, hv₀_milp, hv₀_box⟩ := hne; let Y : ℕ := H.milestoneYears.sup id + 1
  let BCont : Set (HorizonCont Y Asset Period TimeStep Reserve) := {c | (∀ i, c.1 i ∈
    Set.Icc fLo fHi) ∧ (∀ i, c.2.1 i ∈ Set.Icc 0 rHi) ∧ (∀ i, c.2.2 i ∈ Set.Icc sLo sHi)}
  have hBCont_compact : IsCompact BCont := by
    rw [show BCont = {f | ∀ i, f i ∈ Set.Icc fLo fHi} ×ˢ ({r | ∀ i, r i ∈ Set.Icc 0 rHi} ×ˢ
      {s | ∀ i, s i ∈ Set.Icc sLo sHi}) by ext c; simp [BCont]]
    exact (isCompact_pi_Icc fLo fHi).prod ((isCompact_pi_Icc 0 rHi).prod (isCompact_pi_Icc sLo sHi))
  let ZBox : Set (HorizonInt Y Asset Period TimeStep) :=
    {z | (∀ i, (z.1 i : ℝ) ∈ Set.Icc 0 uOnHi) ∧ (∀ i, (z.2 i : ℝ) ∈ Set.Icc 0 uInvHi)}
  have hZBox_fin : ZBox.Finite := by
    rw [show ZBox = {u | ∀ i, (u i : ℝ) ∈ Set.Icc 0 uOnHi} ×ˢ
      {u | ∀ i, (u i : ℝ) ∈ Set.Icc 0 uInvHi} by ext z; simp [ZBox]]
    exact (finite_pi_Icc_int uOnHi).prod (finite_pi_Icc_int uInvHi)
  let Slice : HorizonInt Y Asset Period TimeStep →
      Set (HorizonCont Y Asset Period TimeStep Reserve) :=
    fun z ↦ {c | IsLPFeasible G H C (spliceHorizon Y v₀ c z)} ∩ BCont
  have hSlice_box : ∀ z ∈ ZBox, ∀ c ∈ Slice z,
      InBoxBounds (spliceHorizon Y v₀ c z) fLo fHi rHi sLo sHi uOnHi uInvHi := fun z hz c ⟨_, hc⟩ ↦
    ⟨fun y a α k t ↦ by by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;>
        first | exact hc.1 _ | exact hv₀_box.1 y a α k t,
     fun y a r k t ↦ by by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;>
        first | exact hc.2.1 _ | exact hv₀_box.2.1 y a r k t,
     fun y a k t ↦ by by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;>
        first | exact hc.2.2 _ | exact hv₀_box.2.2.1 y a k t,
     fun y a k t ↦ by by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;>
        first | exact hz.1 _ | exact hv₀_box.2.2.2.1 y a k t,
     fun y a ↦ by by_cases hy : y < Y <;> simp only [spliceHorizon, hy, ↓reduceDIte] <;>
        first | exact hz.2 _ | exact hv₀_box.2.2.2.2 y a⟩
  let ZValid : Set (HorizonInt Y Asset Period TimeStep) := {z ∈ ZBox | (Slice z).Nonempty}
  have hZValid_fin : ZValid.Finite := hZBox_fin.subset fun _ hz ↦ hz.1
  have hv_mem : ∀ v, IsMILPFeasible G H C v → InBoxBounds v fLo fHi rHi sLo sHi uOnHi uInvHi →
      projectInt Y v ∈ ZValid ∧ projectCont Y v ∈ Slice (projectInt Y v) := fun v hmilp hbox ↦ by
    have hcont : projectCont Y v ∈ BCont := ⟨fun x ↦ hbox.1 x.1.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
      fun x ↦ hbox.2.1 x.1.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
      fun x ↦ hbox.2.2.1 x.1.1 x.2.1 x.2.2.1 x.2.2.2⟩
    have hzbox : projectInt Y v ∈ ZBox := ⟨fun x ↦ by
      obtain ⟨m, hm⟩ := hmilp.isIntegralDispatch.unitsOn_int x.1.1 x.2.1 x.2.2.1 x.2.2.2
      simpa [projectInt, ← hm] using hbox.2.2.2.1 x.1.1 x.2.1 x.2.2.1 x.2.2.2, fun x ↦ by
      obtain ⟨m, hm⟩ := hmilp.isIntegralDispatch.unitsInv_int x.1.1 x.2
      simpa [projectInt, ← hm] using hbox.2.2.2.2 x.1.1 x.2⟩
    have hslice : projectCont Y v ∈ Slice (projectInt Y v) := ⟨spliceHorizon_isLPFeasible_of_feas
      hv₀_milp.isLPFeasible hmilp.isLPFeasible hmilp.isIntegralDispatch, hcont⟩
    exact ⟨⟨hzbox, projectCont Y v, hslice⟩, hslice⟩
  have hZValid_ne : hZValid_fin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]; exact ⟨projectInt Y v₀, (hv_mem v₀ hv₀_milp hv₀_box).1⟩
  have hSlice_cont : ∀ z, Continuous (fun c : HorizonCont Y Asset Period TimeStep Reserve ↦
      totalCost G H C (spliceHorizon Y v₀ c z)) := fun z ↦ by
    simp_rw [totalCost_def]
    refine (by simp_rw [investmentCost_def, spliceHorizon]; exact continuous_const :
      Continuous (fun c ↦ investmentCost G H C (spliceHorizon Y v₀ c z))).add ?_
    simp_rw [operationalCost_def]
    exact continuous_finsetSum _ fun y _ ↦ Continuous.mul continuous_const (continuous_finsetSum _
      fun a _ ↦ Continuous.mul continuous_const (continuous_finsetSum _ fun α _ ↦
        continuous_finsetSum _ fun k _ ↦ Continuous.mul continuous_const (continuous_finsetSum _
          fun t _ ↦ continuous_finsetSum _ fun τ _ ↦
            Continuous.mul continuous_const (continuous_splice_flow v₀ z y a α k τ))))
  have hSlice_min : ∀ z : HorizonInt Y Asset Period TimeStep, z ∈ ZValid → ∃ c, c ∈ Slice z ∧
      IsMinOn (fun c' ↦ totalCost G H C (spliceHorizon Y v₀ c' z)) (Slice z) c := fun z hz ↦
    (hBCont_compact.inter_left (isClosed_splice_isLPFeasible G H C v₀ z)).exists_isMinOn
      hz.2 (hSlice_cont z).continuousOn
  choose cMin hcMin_mem hcMin_opt using hSlice_min
  let costMin : HorizonInt Y Asset Period TimeStep → ℝ :=
    fun z ↦ if hz : z ∈ ZValid then totalCost G H C (spliceHorizon Y v₀ (cMin z hz) z) else 0
  obtain ⟨zStar, hzStar_fin, hzStar_min⟩ :=
    Finset.exists_min_image hZValid_fin.toFinset costMin hZValid_ne
  have hzStar : zStar ∈ ZValid := hZValid_fin.mem_toFinset.mp hzStar_fin
  have hint_star : IsIntegralDispatch (spliceHorizon Y v₀ (cMin zStar hzStar) zStar) := by
    rw [isIntegralDispatch_iff]; refine ⟨fun y a k t ↦ ?_, fun y a ↦ ?_⟩ <;> by_cases hy : y < Y
    · exact ⟨zStar.1 (⟨y, hy⟩, a, k, t), by simp [spliceHorizon, hy]⟩
    · simpa [spliceHorizon, hy] using hv₀_milp.isIntegralDispatch.unitsOn_int y a k t
    · exact ⟨zStar.2 (⟨y, hy⟩, a), by simp [spliceHorizon, hy]⟩
    · simpa [spliceHorizon, hy] using hv₀_milp.isIntegralDispatch.unitsInv_int y a
  refine ⟨spliceHorizon Y v₀ (cMin zStar hzStar) zStar, ⟨(hcMin_mem zStar hzStar).1, hint_star⟩,
    hSlice_box zStar hzStar.1 _ (hcMin_mem zStar hzStar), fun v ⟨hmilp, hbox⟩ ↦ ?_⟩
  obtain ⟨hz_mem, hc_mem⟩ := hv_mem v hmilp hbox
  have hz_le := hzStar_min (projectInt Y v) (hZValid_fin.mem_toFinset.mpr hz_mem)
  simp only [costMin, hzStar, hz_mem, ↓reduceDIte] at hz_le
  exact hz_le.trans ((hcMin_opt (projectInt Y v) hz_mem hc_mem).trans_eq
    (spliceHorizon_totalCost_eq (G := G) (H := H) (C := C) (v₀ := v₀) hmilp.isIntegralDispatch))

/-- Under `0 < C.capBound a` and `0 < C.lifetime a` on investable assets, Eqs. (5)–(7) together
with nonnegativity yield explicit uniform finite upper bounds `uOnHi` and `uInvHi` on all
milestone years and active time steps. -/
theorem exists_boxBounds_of_capBound_pos [Finite Asset]
    {G : AssetNetwork Asset} {H : TemporalGrid Asset Period TimeStep AuxStep Reserve}
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (hcap : ∀ a ∈ G.investable, 0 < C.capBound a)
    (hlt : ∀ a ∈ G.investable, 0 < C.lifetime a) :
    ∃ uOnHi uInvHi : ℝ, 0 ≤ uOnHi ∧ 0 ≤ uInvHi ∧ ∀ v : DispatchVars Asset Period TimeStep Reserve,
      AssetWithInvConstraint G H C v → InvPotentialConstraint G H C v →
      AssetWithoutInvConstraint G H C v → ZeroInvOutsideInvestable G v →
      (∀ y a k t, 0 ≤ v.unitsOn y a k t) → (∀ y a, 0 ≤ v.unitsInv y a) →
      (∀ y ∈ H.milestoneYears, ∀ a : Asset, ∀ k ∈ H.periods, ∀ t ∈ H.assetSteps a,
        v.unitsOn y a k t ∈ Set.Icc 0 uOnHi) ∧
      (∀ y ∈ H.milestoneYears, ∀ a : Asset, v.unitsInv y a ∈ Set.Icc 0 uInvHi) := by
  classical
  let _ := Fintype.ofFinite Asset
  let invTerm : ℕ → Asset → ℝ :=
    fun y a ↦ if a ∈ G.investable then max 0 (C.potCap y a / C.capBound a) else 0
  let uInvHi : ℝ := ∑ y ∈ H.milestoneYears, ∑ a : Asset, invTerm y a
  let uOnHi : ℝ := ∑ y ∈ H.milestoneYears, ∑ a : Asset, (max 0 (C.initUnits y a) + invTerm y a)
  have hinvTerm_nn : ∀ y a, 0 ≤ invTerm y a := fun y a ↦
    by by_cases ha : a ∈ G.investable <;> simp [invTerm, ha]
  have huInvHi_nn : 0 ≤ uInvHi :=
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun a _ ↦ hinvTerm_nn y a
  have huOnHi_nn : 0 ≤ uOnHi := Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun a _ ↦
    add_nonneg (le_max_left (0 : ℝ) (C.initUnits y a)) (hinvTerm_nn y a)
  refine ⟨uOnHi, uInvHi, huOnHi_nn, huInvHi_nn, fun v hwith hpot hwithout hz hun_nn hinv_nn ↦ ?_⟩
  have hinv_le : ∀ y ∈ H.milestoneYears, ∀ a ∈ G.investable,
      ∑ ψ ∈ invWindow y (C.lifetime a), v.unitsInv ψ a ≤ invTerm y a := fun y hy a ha ↦ by
    have hdiv := (le_div_iff₀' (hcap a ha)).mpr ((invPotentialAt_iff C v y a).mp
      ((invPotentialConstraint_iff G H C v).mp hpot y hy a ha))
    simpa [invTerm, ha] using hdiv.trans (le_max_right 0 _)
  refine ⟨fun y hy a k hk t ht ↦ ⟨hun_nn y a k t, ?_⟩, fun y hy a ↦ ⟨hinv_nn y a, ?_⟩⟩
  · have hterm_le : v.unitsOn y a k t ≤ max 0 (C.initUnits y a) + invTerm y a := by
      by_cases ha : a ∈ G.investable
      · exact ((assetWithInvAt_iff C v y a k t).mp ((assetWithInvConstraint_iff G H C v).mp hwith
          y hy a ha k hk t ht)).trans (add_le_add (le_max_right 0 _) (hinv_le y hy a ha))
      · exact ((assetWithoutInvAt_iff C v y a k t).mp ((assetWithoutInvConstraint_iff G H C v).mp
          hwithout y hy a ha k hk t ht)).trans (le_add_of_le_of_nonneg (le_max_right 0 _)
          (hinvTerm_nn y a))
    exact hterm_le.trans ((Finset.single_le_sum (fun a' _ ↦ add_nonneg
      (le_max_left (0 : ℝ) (C.initUnits y a')) (hinvTerm_nn y a')) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun y' _ ↦ Finset.sum_nonneg fun a' _ ↦
        add_nonneg (le_max_left (0 : ℝ) (C.initUnits y' a')) (hinvTerm_nn y' a')) hy))
  · by_cases ha : a ∈ G.investable
    · have hself : y ∈ invWindow y (C.lifetime a) := by
        rw [mem_invWindow_iff]; have hlt_a := hlt a ha; exact ⟨by omega, le_rfl⟩
      exact (Finset.single_le_sum (fun ψ _ ↦ hinv_nn ψ a) hself).trans ((hinv_le y hy a ha).trans
        ((Finset.single_le_sum (fun a' _ ↦ hinvTerm_nn y a') (Finset.mem_univ a)).trans
          (Finset.single_le_sum (fun y' _ ↦ Finset.sum_nonneg fun a' _ ↦ hinvTerm_nn y' a') hy)))
    · rw [(zeroInvOutsideInvestable_iff G v).mp hz y a ha]; exact huInvHi_nn

end BoundedMILP

/-! ### Full coupled multi-sector non-vacuity and optimality witness -/

section CoupledWitness

/-- Producer asset index in the 4-asset coupled multi-sector witness. -/
abbrev prodAsset : Fin 4 := 0
/-- Conversion asset index in the 4-asset coupled multi-sector witness. -/
abbrev convAsset : Fin 4 := 1
/-- Storage asset index in the 4-asset coupled multi-sector witness. -/
abbrev storAsset : Fin 4 := 2
/-- Consumption asset index in the 4-asset coupled multi-sector witness. -/
abbrev consAsset : Fin 4 := 3

/-- Directed 4-asset chain `prodAsset → convAsset → storAsset → consAsset` with investable
conversion and balance constraints across all four assets. -/
noncomputable def coupledNetwork : AssetNetwork (Fin 4) where
  graph := ⟨fun u v ↦ (u = prodAsset ∧ v = convAsset) ∨ (u = convAsset ∧ v = storAsset) ∨
    (u = storAsset ∧ v = consAsset)⟩
  conversion := {convAsset}; production := {prodAsset}; consumption := {consAsset}
  transport := ∅; storage := {storAsset}; balance := {prodAsset, convAsset, storAsset, consAsset}
  investable := {convAsset}; sense a := match a with | 0 | 3 => .ge | 1 | 2 => .eq

/-- Canonical `1 × 2` partition-overlap matrix mapping two fine unit steps onto one 2-unit
auxiliary step. -/
noncomputable def coupledAuxMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Optimization.partitionOverlapMatrix
    (Optimization.uniformPartition 2 1) (Optimization.uniformPartition 1 2)

/-- Exact evaluation `coupledAuxMatrix = ![1, 1]` on each column of the `1 × 2` matrix. -/
theorem coupledAuxMatrix_eq :
    coupledAuxMatrix = Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) := by
  ext p τ; fin_cases p; fin_cases τ <;>
    simp only [coupledAuxMatrix, Optimization.partitionOverlapMatrix_apply,
      Optimization.uniformPartition_apply, Optimization.exactOverlapFraction_def,
      Optimization.exactOverlapLen_def, Matrix.of_apply] <;> norm_num

/-- `coupledAuxMatrix` is conservative (`IsConservativeAgg`). -/
theorem isConservativeAgg_coupledAuxMatrix : Optimization.IsConservativeAgg coupledAuxMatrix :=
  Optimization.isConservativeAgg_partitionOverlapMatrix_uniform (by norm_num) (by norm_num)
    (by norm_num)

/-- Multi-year, multi-resolution temporal grid with milestone years `{0, 1}`, 1 representative
period, `TimeStep = Fin 2`, `AuxStep = Fin 1`, 1 reserve type, and conservative `aggAux`/`aggBase`.
-/
noncomputable def coupledGrid : TemporalGrid (Fin 4) (Fin 1) (Fin 2) (Fin 1) (Fin 1) where
  milestoneYears := {0, 1}; periods := Finset.univ; baseSteps := Finset.univ
  assetSteps _ := Finset.univ; auxSteps := Finset.univ; reserves := Finset.univ
  upReserves a := match a with | 1 => Finset.univ | _ => ∅
  downReserves a := match a with | 1 => Finset.univ | _ => ∅
  reserveProviders _ := {convAsset}; prevStep τ := τ + 1
  aggAux _ := coupledAuxMatrix; aggBase _ := 1

/-- Strictly positive parameter configuration (`interestRate = 1 / 10`, `lifetime = 2`,
`η_{conv, stor} = 1 / 2`, `capBound > 0`, `potCap > 0`, `demand > 0`, `reserveReq > 0`,
`invCost > salvageVal`, `varOpCost > 0`). -/
noncomputable def coupledParams : AssetParameters (Fin 4) (Fin 1) (Fin 2) (Fin 1) (Fin 1) where
  capBound a := match a with | 0 => 10 | 1 => 2 | 2 => 4 | 3 => 1
  potCap _ _ := 4; prodMax _ _ _ _ := 1; prodMin _ _ _ _ := 0
  initUnits _ a := match a with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0
  inflow _ _ _ _ := 0; efficiency a α := match a, α with | 1, 2 => 1 / 2 | _, _ => 1
  reserveReq _ _ _ _ := 2; demand _ _ _ _ := 1; production _ _ _ _ := 3; lifetime _ := 2
  yearWeight _ := 1; periodWeight _ _ := 1; varOpCost _ _ := 1; invCost _ _ := 10
  salvageVal _ _ := 2; interestRate := 1 / 10

/-- Integral, nonnegative coupled dispatch and investment witness achieving exact optimality. -/
noncomputable def coupledWitnessVars : DispatchVars (Fin 4) (Fin 1) (Fin 2) (Fin 1) where
  flow y a α _ _ :=
    if y = 0 ∨ y = 1 then match a, α with | 0, 1 => 2 | 1, 2 => 1 | 2, 3 => 1 | _, _ => 0 else 0
  reserve y a _ _ _ := if y = 0 ∨ y = 1 then match a with | 1 => 1 | _ => 0 else 0
  storage y a _ t :=
    if y = 0 ∨ y = 1 then match a with | 2 => (if t = 0 then 1 else 2) | _ => 0 else 0
  unitsOn y a _ _ := if y = 0 ∨ y = 1 then match a with | 3 => 0 | _ => 1 else 0
  unitsInv y a := if y = 0 then match a with | 1 => 1 | _ => 0 else 0

/-- Sanity check: all standing parameter positivity and margin conditions hold on `coupledParams`.
-/
theorem coupled_witness_params_positive :
    (∀ a, 0 < coupledParams.capBound a) ∧ (∀ y a, 0 < coupledParams.potCap y a) ∧
    (∀ y a k t, 0 < coupledParams.demand y a k t) ∧
    (∀ y r k p, 0 < coupledParams.reserveReq y r k p) ∧
    (∀ y a, coupledParams.salvageVal y a < coupledParams.invCost y a) ∧
    (∀ y a, 0 < coupledParams.varOpCost y a) := by
  refine ⟨fun a ↦ ?_, fun _ _ ↦ by norm_num [coupledParams],
    fun _ _ _ _ ↦ by norm_num [coupledParams], fun _ _ _ _ ↦ by norm_num [coupledParams],
    fun _ _ ↦ by norm_num [coupledParams], fun _ _ ↦ by norm_num [coupledParams]⟩
  fin_cases a <;> norm_num [coupledParams]

private lemma coupledNetwork_inAssets (a : Fin 4) :
    coupledNetwork.inAssets a = match a with | 0 => ∅ | 1 => {0} | 2 => {1} | 3 => {2} := by
  fin_cases a <;>
  · ext α; rw [AssetNetwork.mem_inAssets_iff]; dsimp only [coupledNetwork]; revert α; decide

private lemma coupledNetwork_outAssets (a : Fin 4) :
    coupledNetwork.outAssets a = match a with | 0 => {1} | 1 => {2} | 2 => {3} | 3 => ∅ := by
  fin_cases a <;>
  · ext α; rw [AssetNetwork.mem_outAssets_iff]; dsimp only [coupledNetwork]; revert α; decide

private lemma coupledGrid_auxActiveAux (a : Fin 4) (t : Fin 2) :
    coupledGrid.auxActiveAux a t = Finset.univ := by
  ext p; fin_cases p; simp [coupledGrid, TemporalGrid.mem_auxActiveAux_iff, coupledAuxMatrix_eq]

private lemma coupledGrid_auxActiveSteps (a : Fin 4) (p : Fin 1) :
    coupledGrid.auxActiveSteps a p = Finset.univ := by
  ext τ; simp [coupledGrid, TemporalGrid.mem_auxActiveSteps_iff, coupledAuxMatrix_eq]

private lemma coupledGrid_baseActiveSteps (α : Fin 4) (t : Fin 2) :
    coupledGrid.baseActiveSteps α t = {t} := by
  ext τ; fin_cases t <;> fin_cases τ <;> simp [coupledGrid, TemporalGrid.mem_baseActiveSteps_iff]

private lemma coupledGrid_aggAux (a : Fin 4) (p : Fin 1) (τ : Fin 2) :
    coupledGrid.aggAux a p τ = 1 := by
  change coupledAuxMatrix p τ = 1; rw [coupledAuxMatrix_eq]; rfl

private lemma coupled_balance_at_iff (v : DispatchVars (Fin 4) (Fin 1) (Fin 2) (Fin 1)) (y : ℕ) :
    (AssetBalanceAt coupledNetwork coupledGrid coupledParams v y prodAsset 0 0 ↔
      v.flow y prodAsset convAsset 0 0 + v.flow y prodAsset convAsset 0 1 ≤ 6) ∧
    (AssetBalanceAt coupledNetwork coupledGrid coupledParams v y convAsset 0 0 ↔
      v.flow y prodAsset convAsset 0 0 + v.flow y prodAsset convAsset 0 1 =
        2 * (v.flow y convAsset storAsset 0 0 + v.flow y convAsset storAsset 0 1)) ∧
    (AssetBalanceAt coupledNetwork coupledGrid coupledParams v y storAsset 0 0 ↔
      v.flow y convAsset storAsset 0 0 + v.flow y convAsset storAsset 0 1 =
        v.flow y storAsset consAsset 0 0 + v.flow y storAsset consAsset 0 1) ∧
    (AssetBalanceAt coupledNetwork coupledGrid coupledParams v y consAsset 0 0 ↔
      2 ≤ v.flow y storAsset consAsset 0 0 + v.flow y storAsset consAsset 0 1) := by
  simp only [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, coupledNetwork_inAssets,
    coupledNetwork_outAssets, coupledGrid_auxActiveSteps, coupledGrid_aggAux, one_mul,
    Fin.sum_univ_two, coupledParams]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coupledNetwork, Finset.sum_empty, Finset.sum_singleton, Finset.mem_singleton]
    norm_num [Fin.ext_iff]
  · simp only [coupledNetwork, Finset.sum_singleton, Finset.mem_singleton]
    norm_num [div_eq_mul_inv, Fin.ext_iff]; constructor <;> intro h <;> linarith
  · simp only [coupledNetwork, Finset.sum_singleton, Finset.mem_singleton]; norm_num [Fin.ext_iff]
    have hp0 : coupledGrid.prevStep 0 = 1 := rfl; have hp1 : coupledGrid.prevStep 1 = 0 := rfl
    rw [hp0, hp1]; constructor <;> intro h <;> linarith
  · simp only [coupledNetwork, Finset.sum_singleton, Finset.sum_empty, Finset.mem_singleton]
    norm_num [Fin.ext_iff]

private lemma coupled_base_sum (v : DispatchVars (Fin 4) (Fin 1) (Fin 2) (Fin 1)) (y : ℕ)
    (a α : Fin 4) (k : Fin 1) : (∑ t ∈ coupledGrid.baseSteps, ∑ τ ∈ coupledGrid.baseActiveSteps α t,
      coupledGrid.aggBase α t τ * v.flow y a α k τ) = v.flow y a α k 0 + v.flow y a α k 1 := by
  change (∑ t : Fin 2, ∑ τ ∈ coupledGrid.baseActiveSteps α t,
    (1 : Matrix (Fin 2) (Fin 2) ℝ) t τ * v.flow y a α k τ) = _
  rw [Fin.sum_univ_two, coupledGrid_baseActiveSteps α 0, coupledGrid_baseActiveSteps α 1,
    Finset.sum_singleton, Finset.sum_singleton]; simp

private lemma coupled_witness_outFlow {y : ℕ} (hy : y = 0 ∨ y = 1) (a : Fin 4) (t : Fin 2) :
    ∑ α ∈ coupledNetwork.outAssets a, coupledWitnessVars.flow y a α 0 t =
      match a with | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 0 := by
  rcases hy with rfl | rfl <;> fin_cases a <;> simp [coupledNetwork_outAssets, coupledWitnessVars]

private lemma coupled_witness_reserveSum {y : ℕ} (hy : y = 0 ∨ y = 1) (a : Fin 4) (t : Fin 2) :
    (∑ r ∈ coupledGrid.upReserves a, coupledWitnessVars.reserve y a r 0 t =
      if a = 1 then 1 else 0) ∧
    (∑ r ∈ coupledGrid.downReserves a, coupledWitnessVars.reserve y a r 0 t =
      if a = 1 then 1 else 0) := by
  rcases hy with rfl | rfl <;> fin_cases a <;> simp [coupledGrid, coupledWitnessVars]

/-- Non-vacuity witness: `coupledWitnessVars` is MILP-feasible and nonnegative, and all temporal
mapping matrices in `coupledGrid` are conservative. -/
theorem coupled_witness_milp_feasible :
    IsMILPFeasible coupledNetwork coupledGrid coupledParams coupledWitnessVars ∧
    IsNonnegDomain coupledWitnessVars ∧
    (∀ a, Optimization.IsConservativeAgg (coupledGrid.aggAux a)) ∧
    (∀ α, Optimization.IsConservativeAgg (coupledGrid.aggBase α)) := by
  have hnn : IsNonnegDomain coupledWitnessVars := by
    rw [isNonnegDomain_iff]; refine ⟨fun y a r k t ↦ ?_, fun y a k t ↦ ?_, fun y a ↦ ?_⟩ <;>
      fin_cases a <;> dsimp only <;> simp only [coupledWitnessVars] <;> split_ifs <;> norm_num
  have hint : IsIntegralDispatch coupledWitnessVars := by
    rw [isIntegralDispatch_iff]; refine ⟨fun y a k t ↦ ?_, fun y a ↦ ?_⟩ <;> fin_cases a <;>
      dsimp only <;> simp only [coupledWitnessVars] <;> split_ifs <;>
      first | exact ⟨1, Int.cast_one⟩ | exact ⟨0, Int.cast_zero⟩
  have hw0 : invWindow 0 (coupledParams.lifetime convAsset) = {0} := by
    ext ψ; rw [mem_invWindow_iff]; simp [coupledParams]
  have hw1 : invWindow 1 (coupledParams.lifetime convAsset) = {0, 1} := by
    ext ψ; rw [mem_invWindow_iff]; simp [coupledParams]; omega
  have hlp : IsLPFeasible coupledNetwork coupledGrid coupledParams coupledWitnessVars := by
    have hy_mem : ∀ {y}, y ∈ coupledGrid.milestoneYears → y = 0 ∨ y = 1 :=
      fun hy ↦ by simpa [coupledGrid] using hy
    have ha_inv : ∀ {a}, a ∈ coupledNetwork.investable → a = convAsset :=
      fun ha ↦ by simpa [coupledNetwork] using ha
    have ha_ninv : ∀ {a}, a ∉ coupledNetwork.investable → a ≠ convAsset :=
      fun ha ↦ by simpa [coupledNetwork] using ha
    rw [isLPFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy a _ k _ p _
      have hk0 : k = 0 := Subsingleton.elim k 0; have hp0 : p = 0 := Subsingleton.elim p 0
      subst hk0; subst hp0; have hbal := coupled_balance_at_iff coupledWitnessVars y
      fin_cases a <;>
        (first
        | (change AssetBalanceAt _ _ _ _ y 0 0 0; rw [hbal.1])
        | (change AssetBalanceAt _ _ _ _ y 1 0 0; rw [hbal.2.1])
        | (change AssetBalanceAt _ _ _ _ y 2 0 0; rw [hbal.2.2.1])
        | (change AssetBalanceAt _ _ _ _ y 3 0 0; rw [hbal.2.2.2])) <;>
        rcases hy_mem hy with rfl | rfl <;> norm_num [coupledWitnessVars]
    · intro y hy a k _ t _; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
      rw [maxProdAt_iff, coupledGrid_auxActiveAux, coupled_witness_outFlow (hy_mem hy),
        (coupled_witness_reserveSum (hy_mem hy) a t).1]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coupledGrid_aggAux,
        one_mul]
      fin_cases a <;> dsimp only <;> rcases hy_mem hy with rfl | rfl <;>
        norm_num [coupledGrid, coupledParams, coupledWitnessVars]
    · intro y hy a k _ t _; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
      rw [minProdAt_iff, coupledGrid_auxActiveAux, coupled_witness_outFlow (hy_mem hy),
        (coupled_witness_reserveSum (hy_mem hy) a t).2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coupledGrid_aggAux,
        one_mul]
      fin_cases a <;> dsimp only <;> rcases hy_mem hy with rfl | rfl <;>
        norm_num [coupledGrid, coupledParams, coupledWitnessVars]
    · intro y hy r _ k _ p _; rw [reserveReqAt_iff]
      simp only [coupledGrid_auxActiveSteps, coupledGrid_aggAux, one_mul, Fin.sum_univ_two]
      simp only [coupledGrid, Finset.sum_singleton, coupledParams, coupledWitnessVars]
      rcases hy_mem hy with rfl | rfl <;> norm_num
    · intro y hy a ha k _ t _; rw [ha_inv ha, assetWithInvAt_iff]
      rcases hy_mem hy with rfl | rfl
      · rw [hw0]; simp [coupledParams, coupledWitnessVars]
      · rw [hw1, Finset.sum_pair (by norm_num)]; simp [coupledParams, coupledWitnessVars]
    · intro y hy a ha; rw [ha_inv ha, invPotentialAt_iff]
      rcases hy_mem hy with rfl | rfl
      · rw [hw0]; norm_num [coupledParams, coupledWitnessVars]
      · rw [hw1, Finset.sum_pair (by norm_num)]; norm_num [coupledParams, coupledWitnessVars]
    · intro y hy a ha k _ t _; rw [assetWithoutInvAt_iff]
      fin_cases a <;> dsimp only <;> (try exact absurd rfl (ha_ninv ha)) <;>
        rcases hy_mem hy with rfl | rfl <;> norm_num [coupledParams, coupledWitnessVars]
    · intro y a ha; fin_cases a <;> dsimp only <;> (try exact absurd rfl (ha_ninv ha)) <;>
        simp [coupledWitnessVars]
  exact ⟨⟨hlp, hint⟩, hnn, fun _ ↦ isConservativeAgg_coupledAuxMatrix,
    fun _ ↦ Optimization.isConservativeAgg_one⟩

/-- Exact discounted total cost `344 / 11` of the coupled multi-sector witness. -/
theorem coupled_witness_totalCost :
    totalCost coupledNetwork coupledGrid coupledParams coupledWitnessVars = 344 / 11 := by
  rw [totalCost_def, investmentCost_def, operationalCost_def]
  have hinv_eq : (∑ y ∈ coupledGrid.milestoneYears, ∑ a ∈ coupledNetwork.investable, (1 /
      (1 + coupledParams.interestRate) ^ y) * (coupledParams.invCost y a -
        coupledParams.salvageVal y a) * coupledParams.capBound a *
        coupledWitnessVars.unitsInv y a) = 16 := by
    simp only [coupledGrid, coupledNetwork, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
      Finset.sum_singleton, coupledParams, coupledWitnessVars]; norm_num
  have hop_eq : (∑ y ∈ coupledGrid.milestoneYears, (1 / (1 + coupledParams.interestRate) ^ y) *
      coupledParams.yearWeight y * ∑ a : Fin 4, coupledParams.varOpCost y a *
        ∑ α ∈ coupledNetwork.outAssets a, ∑ k ∈ coupledGrid.periods,
          coupledParams.periodWeight y k * ∑ t ∈ coupledGrid.baseSteps,
            ∑ τ ∈ coupledGrid.baseActiveSteps α t,
              coupledGrid.aggBase α t τ * coupledWitnessVars.flow y a α k τ) = 168 / 11 := by
    simp_rw [coupled_base_sum]; simp only [coupledGrid, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
      Fin.sum_univ_four, coupledNetwork_outAssets, Finset.sum_singleton, Finset.sum_empty,
      Finset.univ_unique, Fin.default_eq_zero, coupledParams, coupledWitnessVars]; norm_num
  rw [hinv_eq, hop_eq]; norm_num

/-- Exact global optimality witness: `coupledWitnessVars` achieves the minimum `totalCost` both in
the nonnegative continuous LP relaxation (`IsNonnegLPOptimal`) and in the nonnegative MILP
(`IsNonnegMILPOptimal`). -/
theorem coupled_witness_optimal :
    IsNonnegLPOptimal coupledNetwork coupledGrid coupledParams coupledWitnessVars ∧
    IsNonnegMILPOptimal coupledNetwork coupledGrid coupledParams coupledWitnessVars := by
  have hfeas := coupled_witness_milp_feasible
  have hlp_opt : IsNonnegLPOptimal coupledNetwork coupledGrid coupledParams coupledWitnessVars := by
    rw [isNonnegLPOptimal_iff]; refine ⟨hfeas.1.isLPFeasible, hfeas.2.1, fun v' hv' hnn' ↦ ?_⟩
    have hbal_at : ∀ y : ℕ, y = 0 ∨ y = 1 → ∀ a ∈ coupledNetwork.balance,
        AssetBalanceAt coupledNetwork coupledGrid coupledParams v' y a 0 0 := fun y hy a ha ↦
      (assetBalanceConstraint_iff coupledNetwork coupledGrid coupledParams v').mp hv'.assetBalance y
        (by simp [coupledGrid, hy]) a ha 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0)
    have hyear_flow : ∀ y : ℕ, y = 0 ∨ y = 1 → (2 ≤ v'.flow y storAsset consAsset 0 0 +
        v'.flow y storAsset consAsset 0 1) ∧ (2 ≤ v'.flow y convAsset storAsset 0 0 +
        v'.flow y convAsset storAsset 0 1) ∧ (4 ≤ v'.flow y prodAsset convAsset 0 0 +
        v'.flow y prodAsset convAsset 0 1) := fun y hy ↦ by
      have hbal := coupled_balance_at_iff v' y
      have hcons := hbal.2.2.2.mp (hbal_at y hy consAsset (by simp [coupledNetwork]))
      have hstor := hbal.2.2.1.mp (hbal_at y hy storAsset (by simp [coupledNetwork]))
      have hconv := hbal.2.1.mp (hbal_at y hy convAsset (by simp [coupledNetwork]))
      exact ⟨hcons, by linarith, by linarith⟩
    have hy0 : (0 : ℕ) ∈ coupledGrid.milestoneYears := by simp [coupledGrid]
    have hreq0 := (reserveReqAt_iff coupledGrid coupledParams v' 0 0 0 0).mp
      ((reserveReqConstraint_iff coupledGrid coupledParams v').mp hv'.reserveReq
        0 hy0 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0))
    simp only [coupledGrid_auxActiveSteps, coupledGrid_aggAux, one_mul, Fin.sum_univ_two] at hreq0
    simp only [coupledGrid, Finset.sum_singleton, coupledParams] at hreq0
    have hmax := fun t : Fin 2 ↦ (maxProdAt_iff coupledNetwork coupledGrid coupledParams v' 0 1 0
      t).mp ((maxProdConstraint_iff coupledNetwork coupledGrid coupledParams v').mp hv'.maxProd
        0 hy0 1 0 (Finset.mem_univ 0) t (Finset.mem_univ t))
    have hmax0 := hmax 0; have hmax1 := hmax 1; rw [coupledGrid_auxActiveAux] at hmax0 hmax1
    simp only [coupledNetwork_outAssets, coupledGrid_aggAux, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at hmax0 hmax1
    simp only [coupledGrid, Fin.sum_univ_one, coupledParams] at hmax0 hmax1
    have hwith := fun t : Fin 2 ↦ (assetWithInvAt_iff coupledParams v' 0 1 0 t).mp
      ((assetWithInvConstraint_iff coupledNetwork coupledGrid coupledParams v').mp hv'.assetWithInv
        0 hy0 1 (by simp [coupledNetwork]) 0 (Finset.mem_univ 0) t (Finset.mem_univ t))
    have hw0 : invWindow 0 (coupledParams.lifetime 1) = {0} := by
      ext ψ; rw [mem_invWindow_iff]; simp [coupledParams]
    have hwith0 := hwith 0; have hwith1 := hwith 1
    rw [hw0, Finset.sum_singleton] at hwith0 hwith1; simp only [coupledParams] at hwith0 hwith1
    have huinv0 : 1 ≤ v'.unitsInv 0 convAsset := by
      have hf0 := (hyear_flow 0 (Or.inl rfl)).2.1; linarith
    have huinv1 : 0 ≤ v'.unitsInv 1 convAsset := hnn'.unitsInv_nonneg 1 convAsset
    have hinv_lb : 16 ≤ investmentCost coupledNetwork coupledGrid coupledParams v' := by
      rw [investmentCost_def]; simp only [coupledGrid, coupledNetwork,
        Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), Finset.sum_singleton, coupledParams]
      norm_num; linarith
    have hop_lb : 168 / 11 ≤ operationalCost coupledNetwork coupledGrid coupledParams v' := by
      rw [operationalCost_def]; simp_rw [coupled_base_sum]; simp only [coupledGrid,
        Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), Fin.sum_univ_four, coupledNetwork_outAssets,
        Finset.sum_singleton, Finset.sum_empty, Finset.univ_unique, Fin.default_eq_zero,
        coupledParams]
      have hf0 := hyear_flow 0 (Or.inl rfl); have hf1 := hyear_flow 1 (Or.inr rfl)
      norm_num; linarith
    rw [coupled_witness_totalCost, totalCost_def]; linarith
  exact ⟨hlp_opt, hlp_opt.isNonnegMILPOptimal_of_isIntegralDispatch hfeas.1.isIntegralDispatch⟩

end CoupledWitness

end Optimization.Tulipa
