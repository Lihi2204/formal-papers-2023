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
# Tulipa Energy Model: Balance Specializations, Conservation, and Examples

Formalization of Section 3.1 of `Tulipa-formulation.tex` (`arXiv:2309.07711`, 2023-09-14,
lines 179–532): exact equivalence of the unified asset balance constraint with its five
technology specializations, period-total and network-wide energy conservation under conservative
temporal aggregation, and the three multi-resolution worked examples.

## Main declarations

- **Section 3.1 specializations**: `assetBalanceAt_iff_conversionBalanceAt`,
  `assetBalanceAt_iff_productionBalanceAt`, `assetBalanceAt_iff_consumptionBalanceAt`,
  `assetBalanceAt_iff_transportBalanceAt`, `assetBalanceAt_iff_transportUnitEffBalanceAt`,
  `assetBalanceAt_iff_storageBalanceAt`, `storageBalanceAt_iff_storageDiff`.
- **Period-sum and network energy conservation**: `sum_auxSteps_assetBalanceLHS_eq`,
  `sum_auxSteps_assetBalanceRHS_eq`, `sum_auxSteps_assetBalance_eq_of_eq`,
  `sum_inAssets_flow_eq_sum_outAssets_flow`, `network_energy_conservation`.
- **Fuel cell example (Sec. 3.1.1)**: `FuelCellAsset`, `fuelCellAssetEquivFin4`, `fuelCellGraph`,
  `fuelCellAggAux`, `fuelCellGrid`, `fuelCellParams`, `fuelCell_aggAux_h2_eq`,
  `fuelCell_aggAux_elec_eq`, `fuelCell_aggAux_heat_eq`, `fuelCell_h2_overlap_conservative`,
  `fuelCell_conversion_iff_explicit`, `fuelCell_feasible_witness`.
- **Methane producer example (Sec. 3.1.2)**: `MethaneAsset`, `methaneAssetEquivFin3`,
  `methaneGraph`, `methaneAggAux`, `methaneGrid`, `methaneParams`, `methane_aggAux_eq`,
  `methane_production_iff_explicit`, `methane_feasible_witness`.
- **Electricity exports example (Sec. 3.1.3)**: `ExportsAsset`, `exportsAssetEquivFin3`,
  `exportsGraph`, `exportsAggAux`, `exportsGrid`, `exportsParams`, `exports_aggAux_eq`,
  `exports_consumption_iff_explicit`, `exports_feasible_witness`.

## Source correspondence

Compiled `Tulipa-formulation.tex` (`arXiv:2309.07711`, lines 176–532):

- `\label{sec:balance_constraint}` / Eq. (1) `\label{eq:asset_constraint}` (Secs. 3.1.1–3.1.5,
  lines 180–530): equivalence theorems `assetBalanceAt_iff_*`, `storageBalanceAt_iff_storageDiff`,
  and conservation theorems `sum_auxSteps_*`, `network_energy_conservation`.
- Sec. 3.1.1 (lines 209–307): Fuel cell network, matrices,
  explicit equations, and witness (`FuelCellAsset` through `fuelCell_feasible_witness`).
- Sec. 3.1.2 (lines 321–404): Methane producer network,
  matrices, explicit equations, and witness (`MethaneAsset` through `methane_feasible_witness`).
- Sec. 3.1.3 (lines 418–504): Electricity exports network,
  matrices, explicit equations, and witness (`ExportsAsset` through `exports_feasible_witness`).

## Formalization Notes

- Sec. 3.1.1 (`Tulipa-formulation.tex`, line 222) prints `\mathcal{A}^{out}(a)=\{E,H_2\}` instead
  of `\{E, H\}` (contradicting line 221 and lines 290, 295, 300);
  `fuelCellGraph.outAssets .fc` uses `{.elec, .heat}`.
- Sec. 3.1.1 (`Tulipa-formulation.tex`, line 300) prints `\frac{1}{3}f_{y,H_3,a,k,1}` in the
  $p=3$ equation instead of `\frac{1}{3}f_{y,H_2,a,k,3}` (contradicting line 264 and line 244);
  `fuelCell_conversion_iff_explicit` uses the consistent `v.flow y .h2 .fc k 2` term.
- Secs. 3.1.2–3.1.3 (`Tulipa-formulation.tex`, lines 391, 398, 489, 497) label the two auxiliary
  equations with block end hours $p=6$ and $p=12$ rather than $p=1, 2$ from Tables 2–3;
  `methane_production_iff_explicit` and `exports_consumption_iff_explicit` index them by
  `p : Fin 2` (`0` and `1`).
-/

@[expose] public section

namespace Optimization.Tulipa

/-! ### Section 3.1 specializations of the general asset balance constraint -/

section Specializations

variable {Asset Period TimeStep AuxStep Reserve : Type*} [Fintype Asset]
  (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
  (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
  (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period) (p : AuxStep)

private lemma sum_outAssets_div_one (heff : ∀ α ∈ G.outAssets a, C.efficiency a α = 1) :
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α) =
    ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * v.flow y a α k τ :=
  Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [heff α hα, div_one]

/-- Equivalence between the general asset balance constraint and the conversion specialization when
`a` is neither a production, storage, nor consumption asset and has equality sense. -/
theorem assetBalanceAt_iff_conversionBalanceAt
    (hprod : a ∉ G.production) (hstor : a ∉ G.storage) (hcons : a ∉ G.consumption)
    (hsense : G.sense a = .eq) :
    AssetBalanceAt G H C v y a k p ↔ ConversionBalanceAt G H C v y a k p := by
  rw [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, hsense, BalanceSense.rel_eq,
    ite_eq_right hprod, ite_eq_right hstor, ite_eq_right hcons, add_zero, add_zero, add_zero,
    conversionBalanceAt_iff]

/-- Equivalence between the general asset balance constraint and the unit-efficiency production
specialization when `a` is a production asset outside `G.storage` and `G.consumption` with no
incoming edges and unit outgoing efficiencies. -/
theorem assetBalanceAt_iff_productionBalanceAt
    (hprod : a ∈ G.production) (hstor : a ∉ G.storage) (hcons : a ∉ G.consumption)
    (hin : G.inAssets a = ∅) (heff : ∀ α ∈ G.outAssets a, C.efficiency a α = 1) :
    AssetBalanceAt G H C v y a k p ↔ ProductionBalanceAt G H C v y a k p := by
  rw [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, hin, Finset.sum_empty,
    ite_eq_left hprod, ite_eq_right hstor, ite_eq_right hcons, zero_add, add_zero, add_zero,
    sum_outAssets_div_one G H C v y a k p heff, productionBalanceAt_iff]

/-- Equivalence between the general asset balance constraint and the consumption specialization
when `a` is a consumption asset outside `G.production` and `G.storage` with no outgoing edges. -/
theorem assetBalanceAt_iff_consumptionBalanceAt
    (hcons : a ∈ G.consumption) (hprod : a ∉ G.production) (hstor : a ∉ G.storage)
    (hout : G.outAssets a = ∅) :
    AssetBalanceAt G H C v y a k p ↔ ConsumptionBalanceAt G H C v y a k p := by
  rw [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, hout, Finset.sum_empty,
    ite_eq_right hprod, ite_eq_right hstor, ite_eq_left hcons, add_zero, add_zero, zero_add,
    consumptionBalanceAt_iff]

/-- Equivalence between the general asset balance constraint and the transport balance
specialization when `a` is outside `G.production`, `G.storage`, and `G.consumption` with equality
sense. -/
theorem assetBalanceAt_iff_transportBalanceAt
    (hprod : a ∉ G.production) (hstor : a ∉ G.storage) (hcons : a ∉ G.consumption)
    (hsense : G.sense a = .eq) :
    AssetBalanceAt G H C v y a k p ↔ TransportBalanceAt G H C v y a k p := by
  rw [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, hsense, BalanceSense.rel_eq,
    ite_eq_right hprod, ite_eq_right hstor, ite_eq_right hcons, add_zero, add_zero, add_zero,
    transportBalanceAt_iff]

/-- Equivalence between the general asset balance constraint and the unit-efficiency transport
balance specialization when `a` is outside `G.production`, `G.storage`, and `G.consumption`, has
equality sense, and has unit efficiency on all outgoing edges. -/
theorem assetBalanceAt_iff_transportUnitEffBalanceAt
    (hprod : a ∉ G.production) (hstor : a ∉ G.storage) (hcons : a ∉ G.consumption)
    (hsense : G.sense a = .eq) (heff : ∀ α ∈ G.outAssets a, C.efficiency a α = 1) :
    AssetBalanceAt G H C v y a k p ↔ TransportUnitEffBalanceAt G H v y a k p := by
  rw [assetBalanceAt_iff_transportBalanceAt G H C v y a k p hprod hstor hcons hsense,
    transportBalanceAt_iff, sum_outAssets_div_one G H C v y a k p heff,
    transportUnitEffBalanceAt_iff]

/-- Equivalence between the general asset balance constraint and the storage specialization when
`a` is a storage asset outside `G.production` and `G.consumption` with equality sense. -/
theorem assetBalanceAt_iff_storageBalanceAt
    (hstor : a ∈ G.storage) (hprod : a ∉ G.production) (hcons : a ∉ G.consumption)
    (hsense : G.sense a = .eq) :
    AssetBalanceAt G H C v y a k p ↔ StorageBalanceAt G H C v y a k p := by
  rw [assetBalanceAt_iff, assetBalanceLHS_def, assetBalanceRHS_def, hsense, BalanceSense.rel_eq,
    ite_eq_right hprod, ite_eq_left hstor, ite_eq_right hcons, add_zero, add_zero,
    storageBalanceAt_iff]

/-- Algebraic rearrangement of `StorageBalanceAt` expressing the aggregated storage-level change in
terms of outgoing efficiency-adjusted flows, incoming flows, and storage inflows. -/
theorem storageBalanceAt_iff_storageDiff :
    StorageBalanceAt G H C v y a k p ↔
      (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * (v.storage y a k τ - v.storage y a k (H.prevStep τ))) =
        (∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
          H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α)) -
        (∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p,
          H.aggAux α p τ * v.flow y α a k τ) -
        (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.inflow y a k τ) := by
  rw [storageBalanceAt_iff]
  have hsplit :
      ∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ) =
      (∑ τ ∈ H.auxActiveSteps a p,
        H.aggAux a p τ * (v.storage y a k τ - v.storage y a k (H.prevStep τ))) +
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.inflow y a k τ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  constructor <;> intro h <;> linarith

end Specializations

/-! ### Period-sum and network-wide energy conservation -/

section Conservation

private lemma sum_univ_auxActiveSteps_eq {Asset Period TimeStep AuxStep Reserve : Type*}
    [Fintype TimeStep] [Fintype AuxStep]
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggAux α))
    (hsub : ∀ α p, Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α)
    (α : Asset) (x : TimeStep → ℝ) :
    ∑ p : AuxStep, ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * x τ = ∑ τ : TimeStep, x τ := by
  simp_rw [H.sum_auxActiveSteps_eq_aggRow x (hsub α _)]
  exact Optimization.sum_aggRow_eq_sum_of_isConservativeAgg (hcons α) x

private lemma sum_univ_ite_mem {Asset : Type*} [Fintype Asset]
    (s : Finset Asset) (f : Asset → ℝ) :
    ∑ a : Asset, (@ite ℝ (a ∈ s) (Classical.propDecidable _) (f a) 0) = ∑ a ∈ s, f a := by
  classical
  have hcongr :
      ∑ a : Asset, (@ite ℝ (a ∈ s) (Classical.propDecidable _) (f a) 0) =
      ∑ a : Asset, if a ∈ s then f a else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
  rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter]

/-- Summing `assetBalanceLHS` over `H.auxSteps` eliminates all `aggAux` weights when
`H.auxSteps = Finset.univ`, every `H.aggAux α` is conservative, and every row support is
contained in `H.assetSteps α`. -/
theorem sum_auxSteps_assetBalanceLHS_eq
    {Asset Period TimeStep AuxStep Reserve : Type*}
    [Fintype Asset] [Fintype TimeStep] [Fintype AuxStep]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period)
    (haux : H.auxSteps = Finset.univ)
    (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggAux α))
    (hsub : ∀ α p, Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α) :
    ∑ p ∈ H.auxSteps, assetBalanceLHS G H C v y a k p =
      (∑ α ∈ G.inAssets a, ∑ τ : TimeStep, v.flow y α a k τ) +
        (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
          (∑ τ : TimeStep, C.production y a k τ) 0) +
        (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
          (∑ τ : TimeStep,
            (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) := by
  rw [haux]
  simp only [assetBalanceLHS_def]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hin : ∑ p : AuxStep, ∑ α ∈ G.inAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * v.flow y α a k τ = ∑ α ∈ G.inAssets a, ∑ τ : TimeStep, v.flow y α a k τ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ sum_univ_auxActiveSteps_eq H hcons hsub α (v.flow y α a k)
  have hprod : ∑ p : AuxStep, (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.production y a k τ) 0) =
      (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
        (∑ τ : TimeStep, C.production y a k τ) 0) := by
    split_ifs <;> [exact sum_univ_auxActiveSteps_eq H hcons hsub a (C.production y a k); simp]
  have hstor : ∑ p : AuxStep, (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ *
        (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) =
      (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _) (∑ τ : TimeStep,
        (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) := by
    split_ifs <;> [exact sum_univ_auxActiveSteps_eq H hcons hsub a
      (fun τ ↦ v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ); simp]
  rw [hin, hprod, hstor]

/-- Summing `assetBalanceRHS` over `H.auxSteps` eliminates all `aggAux` weights when
`H.auxSteps = Finset.univ`, every `H.aggAux α` is conservative, and every row support is
contained in `H.assetSteps α`. -/
theorem sum_auxSteps_assetBalanceRHS_eq
    {Asset Period TimeStep AuxStep Reserve : Type*}
    [Fintype Asset] [Fintype TimeStep] [Fintype AuxStep]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period)
    (haux : H.auxSteps = Finset.univ) (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggAux α))
    (hsub : ∀ α p, Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α) :
    ∑ p ∈ H.auxSteps, assetBalanceRHS G H C v y a k p =
      (∑ α ∈ G.outAssets a, ∑ τ : TimeStep, (v.flow y a α k τ / C.efficiency a α)) +
        (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
          (∑ τ : TimeStep, C.demand y a k τ) 0) := by
  rw [haux]
  simp only [assetBalanceRHS_def]
  rw [Finset.sum_add_distrib]
  have hout : ∑ p : AuxStep, ∑ α ∈ G.outAssets a, ∑ τ ∈ H.auxActiveSteps α p,
      H.aggAux α p τ * (v.flow y a α k τ / C.efficiency a α) =
      ∑ α ∈ G.outAssets a, ∑ τ : TimeStep, (v.flow y a α k τ / C.efficiency a α) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦
      sum_univ_auxActiveSteps_eq H hcons hsub α (fun τ ↦ v.flow y a α k τ / C.efficiency a α)
  have hconsTerm : ∑ p : AuxStep, (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
      (∑ τ ∈ H.auxActiveSteps a p, H.aggAux a p τ * C.demand y a k τ) 0) =
      (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
        (∑ τ : TimeStep, C.demand y a k τ) 0) := by
    split_ifs <;> [exact sum_univ_auxActiveSteps_eq H hcons hsub a (C.demand y a k); simp]
  rw [hout, hconsTerm]

/-- Period-total asset balance equality obtained by summing `AssetBalanceAt` over `H.auxSteps`
when `G.sense a = .eq`, `H.auxSteps = Finset.univ`, and every `H.aggAux α` is conservative with
row support contained in `H.assetSteps α`. -/
theorem sum_auxSteps_assetBalance_eq_of_eq
    {Asset Period TimeStep AuxStep Reserve : Type*}
    [Fintype Asset] [Fintype TimeStep] [Fintype AuxStep]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (a : Asset) (k : Period)
    (hsense : G.sense a = .eq) (haux : H.auxSteps = Finset.univ)
    (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggAux α))
    (hsub : ∀ α p, Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α)
    (hbal : ∀ p ∈ H.auxSteps, AssetBalanceAt G H C v y a k p) :
    (∑ α ∈ G.inAssets a, ∑ τ : TimeStep, v.flow y α a k τ) +
      (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
        (∑ τ : TimeStep, C.production y a k τ) 0) +
      (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _)
        (∑ τ : TimeStep,
          (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) =
      (∑ α ∈ G.outAssets a, ∑ τ : TimeStep, (v.flow y a α k τ / C.efficiency a α)) +
        (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
          (∑ τ : TimeStep, C.demand y a k τ) 0) := by
  have hsum :
      ∑ p ∈ H.auxSteps, assetBalanceLHS G H C v y a k p =
      ∑ p ∈ H.auxSteps, assetBalanceRHS G H C v y a k p :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hat := hbal p hp
      rwa [assetBalanceAt_iff, hsense, BalanceSense.rel_eq] at hat
  rwa [sum_auxSteps_assetBalanceLHS_eq G H C v y a k haux hcons hsub,
    sum_auxSteps_assetBalanceRHS_eq G H C v y a k haux hcons hsub] at hsum

/-- Double-counting cancellation of internal network flows between `G.inAssets` and `G.outAssets`.
-/
theorem sum_inAssets_flow_eq_sum_outAssets_flow
    {Asset : Type*} [Fintype Asset] (G : AssetNetwork Asset) (F : Asset → Asset → ℝ) :
    ∑ a : Asset, ∑ α ∈ G.inAssets a, F α a = ∑ a : Asset, ∑ α ∈ G.outAssets a, F a α := by
  classical
  have hlhs :
      ∑ a : Asset, ∑ α ∈ G.inAssets a, F α a =
      ∑ a : Asset, ∑ α : Asset, if α ∈ G.inAssets a then F α a else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hrhs :
      ∑ a : Asset, ∑ α ∈ G.outAssets a, F a α =
      ∑ a : Asset, ∑ α : Asset, if α ∈ G.outAssets a then F a α else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [G.mem_inAssets_iff_mem_outAssets]

/-- Network-wide energy conservation for a representative period `(y, k)`: summing the equality
balance constraint over all assets and auxiliary steps cancels all internal network flows and
equates total production, storage-level change, and storage inflows to total demand. -/
theorem network_energy_conservation
    {Asset Period TimeStep AuxStep Reserve : Type*}
    [Fintype Asset] [Fintype TimeStep] [Fintype AuxStep]
    (G : AssetNetwork Asset) (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    (C : AssetParameters Asset Period TimeStep AuxStep Reserve)
    (v : DispatchVars Asset Period TimeStep Reserve) (y : ℕ) (k : Period)
    (hy : y ∈ H.milestoneYears) (hk : k ∈ H.periods)
    (hbalSet : G.balance = Finset.univ) (hsense : ∀ a, G.sense a = .eq)
    (heff : ∀ a α, α ∈ G.outAssets a → C.efficiency a α = 1)
    (haux : H.auxSteps = Finset.univ)
    (hcons : ∀ α, Optimization.IsConservativeAgg (H.aggAux α))
    (hsub : ∀ α p, Optimization.aggRowSupport (H.aggAux α) p ⊆ H.assetSteps α)
    (hcon : AssetBalanceConstraint G H C v) :
    (∑ a ∈ G.production, ∑ τ : TimeStep, C.production y a k τ) +
      (∑ a ∈ G.storage, ∑ τ : TimeStep, (v.storage y a k τ - v.storage y a k (H.prevStep τ))) +
      (∑ a ∈ G.storage, ∑ τ : TimeStep, C.inflow y a k τ) =
      ∑ a ∈ G.consumption, ∑ τ : TimeStep, C.demand y a k τ := by
  have ha : ∀ a : Asset,
      (∑ α ∈ G.inAssets a, ∑ τ : TimeStep, v.flow y α a k τ) +
        (@ite ℝ (a ∈ G.production) (Classical.propDecidable _)
          (∑ τ : TimeStep, C.production y a k τ) 0) +
        (@ite ℝ (a ∈ G.storage) (Classical.propDecidable _) (∑ τ : TimeStep,
          (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ)) 0) =
      (∑ α ∈ G.outAssets a, ∑ τ : TimeStep, v.flow y a α k τ) +
        (@ite ℝ (a ∈ G.consumption) (Classical.propDecidable _)
          (∑ τ : TimeStep, C.demand y a k τ) 0) := fun a ↦ by
    have ha_bal : a ∈ G.balance := hbalSet ▸ Finset.mem_univ a
    have heq := sum_auxSteps_assetBalance_eq_of_eq G H C v y a k (hsense a) haux hcons hsub
      (fun p hp ↦ hcon y hy a ha_bal k hk p hp)
    have hout : ∑ α ∈ G.outAssets a, ∑ τ : TimeStep, (v.flow y a α k τ / C.efficiency a α) =
        ∑ α ∈ G.outAssets a, ∑ τ : TimeStep, v.flow y a α k τ :=
      Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [heff a α hα, div_one]
    rwa [hout] at heq
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset Asset) = Finset.univ) fun a _ ↦ ha a
  simp only [Finset.sum_add_distrib, sum_univ_ite_mem] at hsum
  have hflow := sum_inAssets_flow_eq_sum_outAssets_flow G
    (fun α a ↦ ∑ τ : TimeStep, v.flow y α a k τ)
  have hstor : ∑ a ∈ G.storage, ∑ τ : TimeStep,
      (v.storage y a k τ - v.storage y a k (H.prevStep τ) + C.inflow y a k τ) =
      (∑ a ∈ G.storage, ∑ τ : TimeStep, (v.storage y a k τ - v.storage y a k (H.prevStep τ))) +
        (∑ a ∈ G.storage, ∑ τ : TimeStep, C.inflow y a k τ) := by simp_rw [Finset.sum_add_distrib]
  linarith

end Conservation

/-! ### Shared multi-resolution matrix evaluation helpers -/

section ExampleHelpers

private lemma partitionOverlapMatrix_uniform_dvd_apply {P T : ℕ} (d : ℕ) {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (p : Fin P) (τ : Fin T) :
    Optimization.partitionOverlapMatrix
        (Optimization.uniformPartition ((d : ℝ) * s) P)
        (Optimization.uniformPartition s T) p τ =
      if τ.val / d = p.val then 1 else 0 := by
  rw [Optimization.partitionOverlapMatrix_apply]
  have hlt : Optimization.uniformPartition s T τ.castSucc <
      Optimization.uniformPartition s T τ.succ :=
    Optimization.uniformPartition_strictMono hs T (Fin.castSucc_lt_succ (i := τ))
  have hcast : ∀ n : ℕ, (n : ℝ) * ((d : ℝ) * s) = ((n * d : ℕ) : ℝ) * s := fun n ↦ by
    push_cast; ring
  simp only [Optimization.uniformPartition_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs with hdiv
  · refine Optimization.exactOverlapFraction_eq_one_of_subset hlt ?_ ?_
    · rw [hcast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hdiv ▸ Nat.div_mul_le_self τ.val d)) hs.le
    · rw [hcast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.div_lt_iff_lt_mul hd).mp (hdiv ▸ Nat.lt_succ_self p.val))) hs.le
  · rcases lt_or_gt_of_ne hdiv with hlt_div | hgt_div
    · refine Optimization.exactOverlapFraction_eq_zero_of_le_left ?_
      rw [hcast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.div_lt_iff_lt_mul hd).mp hlt_div)) hs.le
    · refine Optimization.exactOverlapFraction_eq_zero_of_le_right ?_
      rw [hcast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hd).mp hgt_div)) hs.le

private lemma partitionOverlapMatrix_2_3_eq :
    Optimization.partitionOverlapMatrix
        (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 4 3) =
      Matrix.of (fun (p : Fin 2) (τ : Fin 3) ↦
        match p with
        | 0 => (![1, 1 / 2, 0] : Fin 3 → ℝ) τ | 1 => (![0, 1 / 2, 1] : Fin 3 → ℝ) τ) := by
  ext p τ
  fin_cases p <;> fin_cases τ <;>
    simp only [Optimization.partitionOverlapMatrix_apply, Optimization.uniformPartition_apply,
      Optimization.exactOverlapFraction_def, Optimization.exactOverlapLen_def, Matrix.of_apply] <;>
    norm_num

private lemma partitionOverlapMatrix_uniform_nonneg {P T : ℕ} {stepP stepT : ℝ}
    (hs : 0 < stepT) (p : Fin P) (τ : Fin T) :
    0 ≤ Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition stepP P) (Optimization.uniformPartition stepT T) p τ :=
  Optimization.partitionOverlapMatrix_nonneg
    (fun t ↦ Optimization.uniformPartition_strictMono hs T (Fin.castSucc_lt_succ (i := t))) p τ

private lemma ext_padOverlap_of_eq {P T : ℕ} {stepP stepT : ℝ}
    {M : Matrix (Fin P) (Fin T) ℝ} {R : Fin P → Fin 12 → ℝ}
    (hM : Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition stepP P) (Optimization.uniformPartition stepT T) = M)
    (hR : ∀ (p : Fin P) (τ : Fin 12), (if h : τ.val < T then M p ⟨τ.val, h⟩ else 0) = R p τ) :
    Matrix.of (fun p (τ : Fin 12) ↦ if h : τ.val < T then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition stepP P) (Optimization.uniformPartition stepT T)
      p ⟨τ.val, h⟩ else 0) = Matrix.of R := by
  ext p τ; rw [Matrix.of_apply, Matrix.of_apply]
  split_ifs with hτ
  · rw [congrFun (congrFun hM p) ⟨τ.val, hτ⟩]; simpa [hτ] using hR p τ
  · simpa [hτ] using hR p τ

private lemma ext_padOverlap_dvd {P T : ℕ} (d : ℕ) {s stepP : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hstep : stepP = (d : ℝ) * s) {R : Fin P → Fin 12 → ℝ}
    (hR : ∀ (p : Fin P) (τ : Fin 12),
      (if τ.val < T then (if τ.val / d = p.val then (1 : ℝ) else 0) else 0) = R p τ) :
    Matrix.of (fun p (τ : Fin 12) ↦ if h : τ.val < T then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition stepP P) (Optimization.uniformPartition s T)
      p ⟨τ.val, h⟩ else 0) = Matrix.of R := by
  ext p τ; rw [Matrix.of_apply, Matrix.of_apply, hstep]
  split_ifs with hτ
  · rw [partitionOverlapMatrix_uniform_dvd_apply d hd hs p ⟨τ.val, hτ⟩]; simpa [hτ] using hR p τ
  · simpa [hτ] using hR p τ

private lemma sum_auxActiveSteps_eq_sum_assetSteps {Asset Period TimeStep AuxStep Reserve : Type*}
    (H : TemporalGrid Asset Period TimeStep AuxStep Reserve)
    {α : Asset} {p : AuxStep} (x : TimeStep → ℝ) (hnn : ∀ τ, 0 ≤ H.aggAux α p τ) :
    ∑ τ ∈ H.auxActiveSteps α p, H.aggAux α p τ * x τ =
      ∑ τ ∈ H.assetSteps α, H.aggAux α p τ * x τ := by
  rw [H.auxActiveSteps_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs with hpos
  · rfl
  · simp [le_antisymm (not_lt.mp hpos) (hnn τ)]

private lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_eight]; rfl

private lemma sum_zero_one_two (f : Fin 12 → ℝ) :
    ∑ τ ∈ ({0, 1, 2} : Finset (Fin 12)), f τ = f 0 + f 1 + f 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma sum_zero_one_two_three (f : Fin 12 → ℝ) :
    ∑ τ ∈ ({0, 1, 2, 3} : Finset (Fin 12)), f τ = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma sum_zero_one (f : Fin 12 → ℝ) :
    ∑ τ ∈ ({0, 1} : Finset (Fin 12)), f τ = f 0 + f 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

end ExampleHelpers

/-! ### Section 3.1.1 worked example: fuel cell conversion unit -/

section FuelCellExample

/-- Assets of the Section 3.1.1 fuel cell conversion example: fuel cell (`fc`), hydrogen (`h2`),
electricity (`elec`), and heat (`heat`). -/
inductive FuelCellAsset | fc | h2 | elec | heat deriving DecidableEq, Repr

/-- Explicit equivalence `FuelCellAsset ≃ Fin 4`. -/
def fuelCellAssetEquivFin4 : FuelCellAsset ≃ Fin 4 where
  toFun | .fc => 0 | .h2 => 1 | .elec => 2 | .heat => 3
  invFun | 0 => .fc | 1 => .h2 | 2 => .elec | 3 => .heat
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance on `FuelCellAsset`. -/
instance : Fintype FuelCellAsset := Fintype.ofEquiv (Fin 4) fuelCellAssetEquivFin4.symm

/-- Directed asset network for the fuel cell example (`h2` into `fc`, `elec` and `heat` out). -/
def fuelCellGraph : AssetNetwork FuelCellAsset where
  graph := ⟨fun u v ↦ (u = .h2 ∧ v = .fc) ∨ (u = .fc ∧ (v = .elec ∨ v = .heat))⟩
  conversion := {.fc}; production := ∅; consumption := ∅; transport := ∅; storage := ∅
  balance := {.fc}; investable := ∅; sense := fun _ ↦ .eq

@[simp] lemma fuelCellGraph_inAssets_fc : fuelCellGraph.inAssets .fc = {.h2} := by
  ext α; rw [AssetNetwork.mem_inAssets_iff]; cases α <;> simp [fuelCellGraph]

@[simp] lemma fuelCellGraph_outAssets_fc : fuelCellGraph.outAssets .fc = {.elec, .heat} := by
  ext α; rw [AssetNetwork.mem_outAssets_iff]; cases α <;> simp [fuelCellGraph]

/-- Temporal aggregation matrices `M_{α p τ}` for the fuel cell example (`4h` auxiliary horizon
over a `12h` representative period), built from `Optimization.partitionOverlapMatrix`. -/
noncomputable def fuelCellAggAux : FuelCellAsset → Matrix (Fin 3) (Fin 12) ℝ
  | .h2 => Matrix.of fun p τ ↦ if h : τ.val < 4 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 4 3) (Optimization.uniformPartition 3 4) p ⟨τ.val, h⟩ else 0
  | .elec => Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 4 3) (Optimization.uniformPartition 1 12)
  | .heat => Matrix.of fun p τ ↦ if h : τ.val < 3 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 4 3) (Optimization.uniformPartition 4 3) p ⟨τ.val, h⟩ else 0
  | .fc => 0

/-- Multi-resolution temporal grid for the fuel cell example (`3h` hydrogen, `1h` electricity,
`4h` heat, `4h` auxiliary steps). -/
noncomputable def fuelCellGrid : TemporalGrid FuelCellAsset Unit (Fin 12) (Fin 3) Unit where
  milestoneYears := {0}; periods := Finset.univ; baseSteps := Finset.univ
  assetSteps | .h2 => {0, 1, 2, 3} | .elec => Finset.univ | .heat => {0, 1, 2} | .fc => Finset.univ
  auxSteps := Finset.univ; reserves := ∅; upReserves := fun _ ↦ ∅; downReserves := fun _ ↦ ∅
  reserveProviders := fun _ ↦ ∅; prevStep := fun τ ↦ τ - 1
  aggAux := fuelCellAggAux; aggBase := fun _ ↦ 1

/-- Numerical parameters for the fuel cell example (`η_{fc, elec} = 2 / 5` and
`η_{fc, heat} = 1 / 5`). -/
noncomputable def fuelCellParams : AssetParameters FuelCellAsset Unit (Fin 12) (Fin 3) Unit where
  capBound := 0; potCap := 0; prodMax := 0; prodMin := 0; initUnits := 0; inflow := 0
  efficiency | .fc, .elec => 2 / 5 | .fc, .heat => 1 / 5 | _, _ => 1
  reserveReq := 0; demand := 0; production := 0; lifetime := 0; yearWeight := 1
  periodWeight := 1; varOpCost := 0; invCost := 0; salvageVal := 0; interestRate := 0

private lemma partitionOverlapMatrix_3_4_eq :
    Optimization.partitionOverlapMatrix
        (Optimization.uniformPartition 4 3) (Optimization.uniformPartition 3 4) =
      Matrix.of (fun (p : Fin 3) (τ : Fin 4) ↦
        match p with
        | 0 => (![1, 1 / 3, 0, 0] : Fin 4 → ℝ) τ
        | 1 => (![0, 2 / 3, 2 / 3, 0] : Fin 4 → ℝ) τ
        | 2 => (![0, 0, 1 / 3, 1] : Fin 4 → ℝ) τ) := by
  ext p τ
  fin_cases p <;> fin_cases τ <;>
    simp only [Optimization.partitionOverlapMatrix_apply, Optimization.uniformPartition_apply,
      Optimization.exactOverlapFraction_def, Optimization.exactOverlapLen_def, Matrix.of_apply] <;>
    norm_num

/-- Explicit `3 × 12` matrix values for `fuelCellAggAux .h2` (zero-padded after column `3`). -/
theorem fuelCell_aggAux_h2_eq :
    fuelCellAggAux .h2 = Matrix.of (fun (p : Fin 3) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 2 / 3, 2 / 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 2 => (![0, 0, 1 / 3, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) :=
  ext_padOverlap_of_eq partitionOverlapMatrix_3_4_eq fun p τ ↦ by
    fin_cases p <;> fin_cases τ <;> norm_num

/-- Explicit `3 × 12` matrix values for `fuelCellAggAux .elec`. -/
theorem fuelCell_aggAux_elec_eq :
    fuelCellAggAux .elec = Matrix.of (fun (p : Fin 3) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 2 => (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] : Fin 12 → ℝ) τ) := by
  ext p τ
  rw [fuelCellAggAux, Matrix.of_apply, show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num,
    partitionOverlapMatrix_uniform_dvd_apply 4 (by norm_num) (by norm_num) p τ]
  fin_cases p <;> fin_cases τ <;> norm_num

/-- Explicit `3 × 12` matrix values for `fuelCellAggAux .heat` (zero-padded after column `2`). -/
theorem fuelCell_aggAux_heat_eq :
    fuelCellAggAux .heat = Matrix.of (fun (p : Fin 3) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 2 => (![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) :=
  ext_padOverlap_dvd 1 (by norm_num) (by norm_num) (by norm_num) fun p τ ↦ by
    fin_cases p <;> fin_cases τ <;> norm_num

/-- Conservativity of the `3 × 4` hydrogen overlap matrix on `Fin 3 × Fin 4`. -/
theorem fuelCell_h2_overlap_conservative :
    Optimization.IsConservativeAgg
      (Optimization.partitionOverlapMatrix
        (Optimization.uniformPartition 4 3) (Optimization.uniformPartition 3 4)) :=
  Optimization.isConservativeAgg_partitionOverlapMatrix_uniform (by norm_num) (by norm_num)
    (by norm_num)

private lemma fuelCell_aggAux_nonneg (α : FuelCellAsset) (p : Fin 3) (τ : Fin 12) :
    0 ≤ fuelCellGrid.aggAux α p τ := by
  change 0 ≤ fuelCellAggAux α p τ
  cases α with
  | fc => simp [fuelCellAggAux]
  | elec => exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p τ
  | h2 | heat =>
    rw [fuelCellAggAux, Matrix.of_apply]
    split_ifs <;> [exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p _; exact le_rfl]

/-- Explicit system of three 4-hour conversion balance equations for the fuel cell example. -/
theorem fuelCell_conversion_iff_explicit
    (v : DispatchVars FuelCellAsset Unit (Fin 12) Unit) (y : ℕ) (k : Unit) :
    (∀ p : Fin 3, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v y .fc k p) ↔
      (v.flow y .h2 .fc k 0 + (1 / 3 : ℝ) * v.flow y .h2 .fc k 1 =
        v.flow y .fc .elec k 0 / (2 / 5) + v.flow y .fc .elec k 1 / (2 / 5) +
          v.flow y .fc .elec k 2 / (2 / 5) + v.flow y .fc .elec k 3 / (2 / 5) +
          v.flow y .fc .heat k 0 / (1 / 5)) ∧
      ((2 / 3 : ℝ) * v.flow y .h2 .fc k 1 + (2 / 3 : ℝ) * v.flow y .h2 .fc k 2 =
        v.flow y .fc .elec k 4 / (2 / 5) + v.flow y .fc .elec k 5 / (2 / 5) +
          v.flow y .fc .elec k 6 / (2 / 5) + v.flow y .fc .elec k 7 / (2 / 5) +
          v.flow y .fc .heat k 1 / (1 / 5)) ∧
      ((1 / 3 : ℝ) * v.flow y .h2 .fc k 2 + v.flow y .h2 .fc k 3 =
        v.flow y .fc .elec k 8 / (2 / 5) + v.flow y .fc .elec k 9 / (2 / 5) +
          v.flow y .fc .elec k 10 / (2 / 5) + v.flow y .fc .elec k 11 / (2 / 5) +
          v.flow y .fc .heat k 2 / (1 / 5)) := by
  have hp : ∀ p : Fin 3, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v y .fc k p ↔
      (fuelCellAggAux .h2 p 0 * v.flow y .h2 .fc k 0 + fuelCellAggAux .h2 p 1 * v.flow y .h2 .fc k 1
        + fuelCellAggAux .h2 p 2 * v.flow y .h2 .fc k 2 +
          fuelCellAggAux .h2 p 3 * v.flow y .h2 .fc k 3 =
        (∑ τ : Fin 12, fuelCellAggAux .elec p τ * (v.flow y .fc .elec k τ / (2 / 5))) +
        (fuelCellAggAux .heat p 0 * (v.flow y .fc .heat k 0 / (1 / 5)) +
          fuelCellAggAux .heat p 1 * (v.flow y .fc .heat k 1 / (1 / 5)) +
          fuelCellAggAux .heat p 2 * (v.flow y .fc .heat k 2 / (1 / 5)))) := fun p ↦ by
    rw [conversionBalanceAt_iff, fuelCellGraph_inAssets_fc, fuelCellGraph_outAssets_fc,
      Finset.sum_singleton, Finset.sum_pair (by decide),
      sum_auxActiveSteps_eq_sum_assetSteps fuelCellGrid _ (fuelCell_aggAux_nonneg .h2 p),
      sum_auxActiveSteps_eq_sum_assetSteps fuelCellGrid _ (fuelCell_aggAux_nonneg .elec p),
      sum_auxActiveSteps_eq_sum_assetSteps fuelCellGrid _ (fuelCell_aggAux_nonneg .heat p)]
    simp only [fuelCellGrid, fuelCellParams, sum_zero_one_two_three, sum_zero_one_two]
  simp only [hp]
  rw [Fin.forall_fin_succ, Fin.forall_fin_two,
    fuelCell_aggAux_h2_eq, fuelCell_aggAux_elec_eq, fuelCell_aggAux_heat_eq]
  simp only [sum_univ_twelve, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [add_assoc]

/-- Non-vacuity witness: there exists a strictly positive flow schedule on the fuel cell network
satisfying both `AssetBalanceConstraint` and `ConversionBalanceAt`. -/
theorem fuelCell_feasible_witness :
    ∃ v : DispatchVars FuelCellAsset Unit (Fin 12) Unit,
      (∀ y k τ, 0 < v.flow y .h2 .fc k τ ∧ 0 < v.flow y .fc .elec k τ ∧
        0 < v.flow y .fc .heat k τ) ∧
      AssetBalanceConstraint fuelCellGraph fuelCellGrid fuelCellParams v ∧
      ∀ y k p, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v y .fc k p := by
  let v : DispatchVars FuelCellAsset Unit (Fin 12) Unit :=
    { flow := fun _ a α _ _ ↦
        match a, α with | .h2, .fc => 15 | .fc, .elec => 8 / 5 | .fc, .heat => 4 / 5 | _, _ => 0
      reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
  have hconv : ∀ y k p, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v y .fc k p :=
    fun y k ↦ (fuelCell_conversion_iff_explicit v y k).mpr
      ⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩
  refine ⟨v, fun y k τ ↦ by norm_num [v], fun y _ a ha k _ p _ ↦ ?_, hconv⟩
  obtain rfl : a = .fc := Finset.mem_singleton.mp ha
  exact (assetBalanceAt_iff_conversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v y .fc
    k p (by simp [fuelCellGraph]) (by simp [fuelCellGraph]) (by simp [fuelCellGraph]) rfl).mpr
    (hconv y k p)

end FuelCellExample

/-! ### Section 3.1.2 worked example: methane producer -/

section MethaneExample

/-- Assets of the Section 3.1.2 methane producer example: methane source (`ch4`), gas turbine
(`gt`), and steam-methane reformer (`smr`). -/
inductive MethaneAsset | ch4 | gt | smr deriving DecidableEq, Repr

/-- Explicit equivalence `MethaneAsset ≃ Fin 3`. -/
def methaneAssetEquivFin3 : MethaneAsset ≃ Fin 3 where
  toFun | .ch4 => 0 | .gt => 1 | .smr => 2
  invFun | 0 => .ch4 | 1 => .gt | 2 => .smr
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance on `MethaneAsset`. -/
instance : Fintype MethaneAsset := Fintype.ofEquiv (Fin 3) methaneAssetEquivFin3.symm

/-- Directed asset network for the methane producer example (`ch4` supplies `gt` and `smr` with
`≥` production balance sense). -/
def methaneGraph : AssetNetwork MethaneAsset where
  graph := ⟨fun u v ↦ u = .ch4 ∧ (v = .gt ∨ v = .smr)⟩
  conversion := ∅; production := {.ch4}; consumption := ∅; transport := ∅; storage := ∅
  balance := {.ch4}; investable := ∅; sense := fun _ ↦ .ge

@[simp] lemma methaneGraph_inAssets_ch4 : methaneGraph.inAssets .ch4 = ∅ := by
  ext α; rw [AssetNetwork.mem_inAssets_iff]; cases α <;> simp [methaneGraph]

@[simp] lemma methaneGraph_outAssets_ch4 : methaneGraph.outAssets .ch4 = {.gt, .smr} := by
  ext α; rw [AssetNetwork.mem_outAssets_iff]; cases α <;> simp [methaneGraph]

/-- Temporal aggregation matrices `M_{α p τ}` for the methane producer example (`6h` auxiliary
horizon over a `12h` representative period), built from `Optimization.partitionOverlapMatrix`. -/
noncomputable def methaneAggAux : MethaneAsset → Matrix (Fin 2) (Fin 12) ℝ
  | .ch4 => Matrix.of fun p τ ↦ if h : τ.val < 2 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 6 2) p ⟨τ.val, h⟩ else 0
  | .gt => Matrix.of fun p τ ↦ if h : τ.val < 4 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 3 4) p ⟨τ.val, h⟩ else 0
  | .smr => Matrix.of fun p τ ↦ if h : τ.val < 3 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 4 3) p ⟨τ.val, h⟩ else 0

/-- Multi-resolution temporal grid for the methane producer example (`6h` methane, `3h` gas
turbine, `4h` steam-methane reformer, `6h` auxiliary steps). -/
noncomputable def methaneGrid : TemporalGrid MethaneAsset Unit (Fin 12) (Fin 2) Unit where
  milestoneYears := {0}; periods := Finset.univ; baseSteps := Finset.univ
  assetSteps | .ch4 => {0, 1} | .gt => {0, 1, 2, 3} | .smr => {0, 1, 2}
  auxSteps := Finset.univ; reserves := ∅; upReserves := fun _ ↦ ∅; downReserves := fun _ ↦ ∅
  reserveProviders := fun _ ↦ ∅; prevStep := fun τ ↦ τ - 1
  aggAux := methaneAggAux; aggBase := fun _ ↦ 1

/-- Numerical parameters for the methane producer example (`η = 1` and available methane
production `10`). -/
noncomputable def methaneParams : AssetParameters MethaneAsset Unit (Fin 12) (Fin 2) Unit where
  capBound := 0; potCap := 0; prodMax := 0; prodMin := 0; initUnits := 0; inflow := 0
  efficiency := fun _ _ ↦ 1; reserveReq := 0; demand := 0; production := fun _ _ _ _ ↦ 10
  lifetime := 0; yearWeight := 1; periodWeight := 1; varOpCost := 0; invCost := 0
  salvageVal := 0; interestRate := 0

/-- Explicit `2 × 12` matrix values for `methaneAggAux` (zero-padded beyond each asset's steps).
-/
theorem methane_aggAux_eq :
    methaneAggAux .ch4 = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) ∧
    methaneAggAux .gt = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) ∧
    methaneAggAux .smr = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 1 / 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ext_padOverlap_dvd 1 (by norm_num) (by norm_num) (by norm_num) fun p τ ↦ by
      fin_cases p <;> fin_cases τ <;> norm_num
  · exact ext_padOverlap_dvd 2 (by norm_num) (by norm_num) (by norm_num) fun p τ ↦ by
      fin_cases p <;> fin_cases τ <;> norm_num
  · exact ext_padOverlap_of_eq partitionOverlapMatrix_2_3_eq fun p τ ↦ by
      fin_cases p <;> fin_cases τ <;> norm_num

private lemma methane_aggAux_nonneg (α : MethaneAsset) (p : Fin 2) (τ : Fin 12) :
    0 ≤ methaneGrid.aggAux α p τ := by
  change 0 ≤ methaneAggAux α p τ
  cases α <;>
    · rw [methaneAggAux, Matrix.of_apply]
      split_ifs <;> [exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p _; exact le_rfl]

/-- Explicit pair of 6-hour production balance inequalities for the methane producer example at
`p = 0, 1`. -/
theorem methane_production_iff_explicit
    (C : AssetParameters MethaneAsset Unit (Fin 12) (Fin 2) Unit)
    (v : DispatchVars MethaneAsset Unit (Fin 12) Unit) (y : ℕ) (k : Unit) :
    (∀ p : Fin 2, ProductionBalanceAt methaneGraph methaneGrid C v y .ch4 k p) ↔
      (v.flow y .ch4 .gt k 0 + v.flow y .ch4 .gt k 1 +
          v.flow y .ch4 .smr k 0 + (1 / 2 : ℝ) * v.flow y .ch4 .smr k 1 ≤
        C.production y .ch4 k 0) ∧
      (v.flow y .ch4 .gt k 2 + v.flow y .ch4 .gt k 3 +
          (1 / 2 : ℝ) * v.flow y .ch4 .smr k 1 + v.flow y .ch4 .smr k 2 ≤
        C.production y .ch4 k 1) := by
  have hp : ∀ p : Fin 2, ProductionBalanceAt methaneGraph methaneGrid C v y .ch4 k p ↔
      (methaneAggAux .gt p 0 * v.flow y .ch4 .gt k 0 + methaneAggAux .gt p 1 * v.flow y .ch4 .gt k 1
        + methaneAggAux .gt p 2 * v.flow y .ch4 .gt k 2 +
          methaneAggAux .gt p 3 * v.flow y .ch4 .gt k 3) +
        (methaneAggAux .smr p 0 * v.flow y .ch4 .smr k 0 +
          methaneAggAux .smr p 1 * v.flow y .ch4 .smr k 1 +
          methaneAggAux .smr p 2 * v.flow y .ch4 .smr k 2) ≤
        (methaneAggAux .ch4 p 0 * C.production y .ch4 k 0 +
          methaneAggAux .ch4 p 1 * C.production y .ch4 k 1) := fun p ↦ by
    rw [productionBalanceAt_iff, methaneGraph_outAssets_ch4, Finset.sum_pair (by decide),
      sum_auxActiveSteps_eq_sum_assetSteps methaneGrid _ (methane_aggAux_nonneg .ch4 p),
      sum_auxActiveSteps_eq_sum_assetSteps methaneGrid _ (methane_aggAux_nonneg .gt p),
      sum_auxActiveSteps_eq_sum_assetSteps methaneGrid _ (methane_aggAux_nonneg .smr p)]
    change BalanceSense.rel .ge _ _ ↔ _
    rw [BalanceSense.rel_ge]
    simp only [methaneGrid, sum_zero_one, sum_zero_one_two_three, sum_zero_one_two]
  simp only [hp]
  rcases methane_aggAux_eq with ⟨hch4, hgt, hsmr⟩
  rw [Fin.forall_fin_two, hch4, hgt, hsmr]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [add_assoc]

/-- Non-vacuity witness: there exists a strictly positive flow schedule on the methane producer
network satisfying both `AssetBalanceConstraint` and `ProductionBalanceAt`. -/
theorem methane_feasible_witness :
    ∃ v : DispatchVars MethaneAsset Unit (Fin 12) Unit,
      (∀ y k τ, 0 < v.flow y .ch4 .gt k τ ∧ 0 < v.flow y .ch4 .smr k τ) ∧
      AssetBalanceConstraint methaneGraph methaneGrid methaneParams v ∧
      ∀ y k p, ProductionBalanceAt methaneGraph methaneGrid methaneParams v y .ch4 k p := by
  let v : DispatchVars MethaneAsset Unit (Fin 12) Unit :=
    { flow := fun _ a α _ _ ↦
        match a, α with | .ch4, .gt => 3 | .ch4, .smr => 2 | _, _ => 0
      reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
  have hprod : ∀ y k p, ProductionBalanceAt methaneGraph methaneGrid methaneParams v y .ch4 k p :=
    fun y k ↦ (methane_production_iff_explicit methaneParams v y k).mpr
      ⟨by norm_num [v, methaneParams], by norm_num [v, methaneParams]⟩
  refine ⟨v, fun y k τ ↦ by norm_num [v], fun y _ a ha k _ p _ ↦ ?_, hprod⟩
  obtain rfl : a = .ch4 := Finset.mem_singleton.mp ha
  exact (assetBalanceAt_iff_productionBalanceAt methaneGraph methaneGrid methaneParams v y .ch4
    k p (by simp [methaneGraph]) (by simp [methaneGraph]) (by simp [methaneGraph])
    methaneGraph_inAssets_ch4 (fun _ _ ↦ rfl)).mpr (hprod y k p)

end MethaneExample

/-! ### Section 3.1.3 worked example: electricity exports -/

section ExportsExample

/-- Assets of the Section 3.1.3 electricity exports example: supply node 1 (`n1`), supply node 2
(`n2`), and export demand (`exp`). -/
inductive ExportsAsset | n1 | n2 | exp deriving DecidableEq, Repr

/-- Explicit equivalence `ExportsAsset ≃ Fin 3`. -/
def exportsAssetEquivFin3 : ExportsAsset ≃ Fin 3 where
  toFun | .n1 => 0 | .n2 => 1 | .exp => 2
  invFun | 0 => .n1 | 1 => .n2 | 2 => .exp
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance on `ExportsAsset`. -/
instance : Fintype ExportsAsset := Fintype.ofEquiv (Fin 3) exportsAssetEquivFin3.symm

/-- Directed asset network for the electricity exports example (`n1` and `n2` feed `exp` with `≤`
consumption balance sense). -/
def exportsGraph : AssetNetwork ExportsAsset where
  graph := ⟨fun u v ↦ (u = .n1 ∨ u = .n2) ∧ v = .exp⟩
  conversion := ∅; production := ∅; consumption := {.exp}; transport := ∅; storage := ∅
  balance := {.exp}; investable := ∅; sense := fun _ ↦ .le

@[simp] lemma exportsGraph_inAssets_exp : exportsGraph.inAssets .exp = {.n1, .n2} := by
  ext α; rw [AssetNetwork.mem_inAssets_iff]; cases α <;> simp [exportsGraph]

@[simp] lemma exportsGraph_outAssets_exp : exportsGraph.outAssets .exp = ∅ := by
  ext α; rw [AssetNetwork.mem_outAssets_iff]; cases α <;> simp [exportsGraph]

/-- Temporal aggregation matrices `M_{α p τ}` for the electricity exports example (`6h` auxiliary
horizon over a `12h` representative period), built from `Optimization.partitionOverlapMatrix`. -/
noncomputable def exportsAggAux : ExportsAsset → Matrix (Fin 2) (Fin 12) ℝ
  | .n1 => Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 1 12)
  | .n2 => Matrix.of fun p τ ↦ if h : τ.val < 3 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 4 3) p ⟨τ.val, h⟩ else 0
  | .exp => Matrix.of fun p τ ↦ if h : τ.val < 2 then Optimization.partitionOverlapMatrix
      (Optimization.uniformPartition 6 2) (Optimization.uniformPartition 6 2) p ⟨τ.val, h⟩ else 0

/-- Multi-resolution temporal grid for the electricity exports example (`1h` node 1, `4h` node 2,
`6h` exports, `6h` auxiliary steps). -/
noncomputable def exportsGrid : TemporalGrid ExportsAsset Unit (Fin 12) (Fin 2) Unit where
  milestoneYears := {0}; periods := Finset.univ; baseSteps := Finset.univ
  assetSteps | .n1 => Finset.univ | .n2 => {0, 1, 2} | .exp => {0, 1}
  auxSteps := Finset.univ; reserves := ∅; upReserves := fun _ ↦ ∅; downReserves := fun _ ↦ ∅
  reserveProviders := fun _ ↦ ∅; prevStep := fun τ ↦ τ - 1
  aggAux := exportsAggAux; aggBase := fun _ ↦ 1

/-- Numerical parameters for the electricity exports example (unit efficiency and export demand
profile `10`). -/
noncomputable def exportsParams : AssetParameters ExportsAsset Unit (Fin 12) (Fin 2) Unit where
  capBound := 0; potCap := 0; prodMax := 0; prodMin := 0; initUnits := 0; inflow := 0
  efficiency := fun _ _ ↦ 1; reserveReq := 0; demand := fun _ _ _ _ ↦ 10; production := 0
  lifetime := 0; yearWeight := 1; periodWeight := 1; varOpCost := 0; invCost := 0
  salvageVal := 0; interestRate := 0

/-- Explicit `2 × 12` matrix values for `exportsAggAux` (zero-padded beyond each asset's steps).
-/
theorem exports_aggAux_eq :
    exportsAggAux .n1 = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] : Fin 12 → ℝ) τ) ∧
    exportsAggAux .n2 = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 1 / 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) ∧
    exportsAggAux .exp = Matrix.of (fun (p : Fin 2) (τ : Fin 12) ↦
      match p with
      | 0 => (![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ
      | 1 => (![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) τ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p τ
    rw [exportsAggAux, Matrix.of_apply, show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num,
      partitionOverlapMatrix_uniform_dvd_apply 6 (by norm_num) (by norm_num) p τ]
    fin_cases p <;> fin_cases τ <;> norm_num
  · exact ext_padOverlap_of_eq partitionOverlapMatrix_2_3_eq fun p τ ↦ by
      fin_cases p <;> fin_cases τ <;> norm_num
  · exact ext_padOverlap_dvd 1 (by norm_num) (by norm_num) (by norm_num) fun p τ ↦ by
      fin_cases p <;> fin_cases τ <;> norm_num

private lemma exports_aggAux_nonneg (α : ExportsAsset) (p : Fin 2) (τ : Fin 12) :
    0 ≤ exportsGrid.aggAux α p τ := by
  change 0 ≤ exportsAggAux α p τ
  cases α with
  | n1 => exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p τ
  | n2 =>
    rw [exportsAggAux, Matrix.of_apply]
    split_ifs <;> [exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p _; exact le_rfl]
  | exp =>
    rw [exportsAggAux, Matrix.of_apply]
    split_ifs <;> [exact partitionOverlapMatrix_uniform_nonneg (by norm_num) p _; exact le_rfl]

/-- Explicit pair of 6-hour consumption balance inequalities for the electricity exports example at
`p = 0, 1`. -/
theorem exports_consumption_iff_explicit
    (C : AssetParameters ExportsAsset Unit (Fin 12) (Fin 2) Unit)
    (v : DispatchVars ExportsAsset Unit (Fin 12) Unit) (y : ℕ) (k : Unit) :
    (∀ p : Fin 2, ConsumptionBalanceAt exportsGraph exportsGrid C v y .exp k p) ↔
      (v.flow y .n1 .exp k 0 + v.flow y .n1 .exp k 1 + v.flow y .n1 .exp k 2 +
          v.flow y .n1 .exp k 3 + v.flow y .n1 .exp k 4 + v.flow y .n1 .exp k 5 +
          v.flow y .n2 .exp k 0 + (1 / 2 : ℝ) * v.flow y .n2 .exp k 1 ≤
        C.demand y .exp k 0) ∧
      (v.flow y .n1 .exp k 6 + v.flow y .n1 .exp k 7 + v.flow y .n1 .exp k 8 +
          v.flow y .n1 .exp k 9 + v.flow y .n1 .exp k 10 + v.flow y .n1 .exp k 11 +
          (1 / 2 : ℝ) * v.flow y .n2 .exp k 1 + v.flow y .n2 .exp k 2 ≤
        C.demand y .exp k 1) := by
  have hp : ∀ p : Fin 2, ConsumptionBalanceAt exportsGraph exportsGrid C v y .exp k p ↔
      (∑ τ : Fin 12, exportsAggAux .n1 p τ * v.flow y .n1 .exp k τ) +
        (exportsAggAux .n2 p 0 * v.flow y .n2 .exp k 0 +
          exportsAggAux .n2 p 1 * v.flow y .n2 .exp k 1 +
          exportsAggAux .n2 p 2 * v.flow y .n2 .exp k 2) ≤
        (exportsAggAux .exp p 0 * C.demand y .exp k 0 +
          exportsAggAux .exp p 1 * C.demand y .exp k 1) := fun p ↦ by
    rw [consumptionBalanceAt_iff, exportsGraph_inAssets_exp, Finset.sum_pair (by decide),
      sum_auxActiveSteps_eq_sum_assetSteps exportsGrid _ (exports_aggAux_nonneg .n1 p),
      sum_auxActiveSteps_eq_sum_assetSteps exportsGrid _ (exports_aggAux_nonneg .n2 p),
      sum_auxActiveSteps_eq_sum_assetSteps exportsGrid _ (exports_aggAux_nonneg .exp p)]
    change BalanceSense.rel .le _ _ ↔ _
    rw [BalanceSense.rel_le]
    simp only [exportsGrid, sum_zero_one_two, sum_zero_one]
  simp only [hp]
  rcases exports_aggAux_eq with ⟨hn1, hn2, hexp⟩
  rw [Fin.forall_fin_two, hn1, hn2, hexp]
  simp only [sum_univ_twelve, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [add_assoc]

/-- Non-vacuity witness: there exists a strictly positive flow schedule on the electricity exports
network satisfying both `AssetBalanceConstraint` and `ConsumptionBalanceAt`. -/
theorem exports_feasible_witness :
    ∃ v : DispatchVars ExportsAsset Unit (Fin 12) Unit,
      (∀ y k τ, 0 < v.flow y .n1 .exp k τ ∧ 0 < v.flow y .n2 .exp k τ) ∧
      AssetBalanceConstraint exportsGraph exportsGrid exportsParams v ∧
      ∀ y k p, ConsumptionBalanceAt exportsGraph exportsGrid exportsParams v y .exp k p := by
  let v : DispatchVars ExportsAsset Unit (Fin 12) Unit :=
    { flow := fun _ a α _ _ ↦
        match a, α with | .n1, .exp => 1 | .n2, .exp => 2 | _, _ => 0
      reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
  have hcons : ∀ y k p, ConsumptionBalanceAt exportsGraph exportsGrid exportsParams v y .exp k p :=
    fun y k ↦ (exports_consumption_iff_explicit exportsParams v y k).mpr
      ⟨by norm_num [v, exportsParams], by norm_num [v, exportsParams]⟩
  refine ⟨v, fun y k τ ↦ by norm_num [v], fun y _ a ha k _ p _ ↦ ?_, hcons⟩
  obtain rfl : a = .exp := Finset.mem_singleton.mp ha
  exact (assetBalanceAt_iff_consumptionBalanceAt exportsGraph exportsGrid exportsParams v y .exp
    k p (by simp [exportsGraph]) (by simp [exportsGraph]) (by simp [exportsGraph])
    exportsGraph_outAssets_exp).mpr (hcons y k p)

end ExportsExample

end Optimization.Tulipa
