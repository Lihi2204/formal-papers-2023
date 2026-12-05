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

public import Papers.arxiv_2309_07711.Balance

/-!
# Tulipa Energy Model: Formulation Discrepancies and Repaired Witnesses

Concrete counterexamples and sharp repaired formulations documenting statement discrepancies in
`Tulipa-formulation.tex` (`arXiv:2309.07711`, 2023-09-14).

## Main declarations

- **Fuel-cell output set and `p = 3` step index (Sec. 3.1.1)**: `fuelCellGraphMisprinted`,
  `erratum_fuelCell_outAssets_mismatch`, `fuelCell_outAssets_repair`,
  `erratum_fuelCell_p3_step_mismatch`.
- **Reserve-requirement inner asset index (Sec. 3.3, Eq. (4))**: `reserveTwoGrid`,
  `reserveTwoParams`, `reserveTwo_req_iff_explicit`, `erratum_reserveReq_alpha_mismatch`.
- **Methane and exports auxiliary block labels (Secs. 3.1.2–3.1.3)**:
  `erratum_auxStep_label_out_of_range`.

## Source correspondence

Compiled `Tulipa-formulation.tex` (`arXiv:2309.07711`, 2023-09-14):

- Sec. 3.1.1 (`\label{tab:mapping_matrix_cv_ex}`, lines 218–307): `fuelCellGraphMisprinted`
  (line 222), `erratum_fuelCell_outAssets_mismatch`, `fuelCell_outAssets_repair`, and
  `erratum_fuelCell_p3_step_mismatch` (line 300).
- Secs. 3.1.2–3.1.3 (`\label{tab:mapping_matrix_p_ex}`,
  lines 365–404 and 463–504): `erratum_auxStep_label_out_of_range` (lines 391, 398, 489, 497).
- Sec. 3.3 (`\label{sec:reserve_requirement}`, Eq. (4) `\label{eq:reserve_requirement}`,
  lines 560–568): `reserveTwoGrid`, `reserveTwoParams`, `reserveTwo_req_iff_explicit`, and
  `erratum_reserveReq_alpha_mismatch` (line 565).

## Formalization Notes

- Sec. 3.1.1 (line 222) prints `\mathcal{A}^{out}(a)=\{E,H_2\}` instead of `\{E, H\}`;
  `fuelCellGraph.outAssets .fc` repairs this to `{.elec, .heat}` via
  `fuelCell_conversion_iff_explicit`.
- Sec. 3.1.1 (line 300) prints `\frac{1}{3}f_{y,H_3,a,k,1}` in the $p=3$ equation instead of
  `\frac{1}{3}f_{y,H_2,a,k,3}`; `fuelCell_conversion_iff_explicit` uses `v.flow y .h2 .fc k 2`.
- Sec. 3.3 (Eq. (4), line 565) prints `\alpha` in the inner temporal sum while binding
  `a \in \Omega_{ar}`; `ReserveReqAt` uses `a`.
- Secs. 3.1.2–3.1.3 (lines 391, 398, 489, 497) label the two auxiliary equations `$p=6$` and
  `$p=12$` instead of the 2-row `Fin 2` index labels `p = 1, 2` from the aggregation matrices.
-/

@[expose] public section

namespace Optimization.Tulipa

/-! ### Discrepancy 1: Fuel-cell output set and `p = 3` hydrogen step index -/

section FuelCellErrata

/-- Fuel-cell network matching the literal output set `{.elec, .h2}` in place of
`{.elec, .heat}`. -/
def fuelCellGraphMisprinted : AssetNetwork FuelCellAsset where
  graph := ⟨fun u v ↦ (u = .h2 ∧ v = .fc) ∨ (u = .fc ∧ (v = .elec ∨ v = .h2))⟩
  conversion := {.fc}; production := ∅; consumption := ∅; transport := ∅; storage := ∅
  balance := {.fc}; investable := ∅; sense := fun _ ↦ .eq

@[simp] lemma fuelCellGraphMisprinted_inAssets_fc :
    fuelCellGraphMisprinted.inAssets .fc = {.h2} := by
  ext α; rw [AssetNetwork.mem_inAssets_iff]; cases α <;> simp [fuelCellGraphMisprinted]

@[simp] lemma fuelCellGraphMisprinted_outAssets_fc :
    fuelCellGraphMisprinted.outAssets .fc = {.elec, .h2} := by
  ext α; rw [AssetNetwork.mem_outAssets_iff]; cases α <;> simp [fuelCellGraphMisprinted]

private lemma fuelCellGraph_prod_empty : fuelCellGraph.production = ∅ := rfl
private lemma fuelCellGraph_stor_empty : fuelCellGraph.storage = ∅ := rfl
private lemma fuelCellGraph_cons_empty : fuelCellGraph.consumption = ∅ := rfl
private lemma fuelCellGraph_balance_eq : fuelCellGraph.balance = {.fc} := rfl
private lemma fuelCellGraph_sense_fc : fuelCellGraph.sense .fc = .eq := rfl
private lemma fuelCellGrid_milestone_eq : fuelCellGrid.milestoneYears = {0} := rfl
private lemma fuelCellGrid_periods_eq : fuelCellGrid.periods = Finset.univ := rfl
private lemma fuelCellGrid_auxSteps_eq : fuelCellGrid.auxSteps = Finset.univ := rfl
private lemma fuelCellGrid_aggAux_eq : fuelCellGrid.aggAux = fuelCellAggAux := rfl
private lemma fuelCellGrid_assetSteps_h2 : fuelCellGrid.assetSteps .h2 = {0, 1, 2, 3} := rfl
private lemma fuelCellGrid_assetSteps_elec : fuelCellGrid.assetSteps .elec = Finset.univ := rfl
private lemma fuelCellParams_eff_elec : fuelCellParams.efficiency .fc .elec = 2 / 5 := rfl
private lemma fuelCellParams_eff_heat : fuelCellParams.efficiency .fc .heat = 1 / 5 := rfl
private lemma fuelCellParams_eff_h2 : fuelCellParams.efficiency .fc .h2 = 1 := rfl

private lemma fuelCell_assetBalance_iff_conversion
    (v : DispatchVars FuelCellAsset Unit (Fin 12) Unit) :
    AssetBalanceConstraint fuelCellGraph fuelCellGrid fuelCellParams v ↔
      ∀ p : Fin 3, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0 .fc () p := by
  rw [assetBalanceConstraint_iff, fuelCellGraph_balance_eq, fuelCellGrid_milestone_eq,
    fuelCellGrid_periods_eq, fuelCellGrid_auxSteps_eq]
  have hprod : FuelCellAsset.fc ∉ fuelCellGraph.production := by
    rw [fuelCellGraph_prod_empty]; exact Finset.notMem_empty _
  have hstor : FuelCellAsset.fc ∉ fuelCellGraph.storage := by
    rw [fuelCellGraph_stor_empty]; exact Finset.notMem_empty _
  have hcons : FuelCellAsset.fc ∉ fuelCellGraph.consumption := by
    rw [fuelCellGraph_cons_empty]; exact Finset.notMem_empty _
  constructor
  · intro h p
    exact (assetBalanceAt_iff_conversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0
      .fc () p hprod hstor hcons fuelCellGraph_sense_fc).mp
      (h 0 (Finset.mem_singleton_self 0) .fc (Finset.mem_singleton_self _) () (Finset.mem_univ _)
        p (Finset.mem_univ _))
  · intro h y hy a ha k _ p _
    obtain rfl : y = 0 := Finset.mem_singleton.mp hy
    obtain rfl : a = .fc := Finset.mem_singleton.mp ha
    exact (assetBalanceAt_iff_conversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0
      .fc () p hprod hstor hcons fuelCellGraph_sense_fc).mpr (h p)

private lemma fuelCellGraphMisprinted_conversion_p0_iff
    (v : DispatchVars FuelCellAsset Unit (Fin 12) Unit) :
    ConversionBalanceAt fuelCellGraphMisprinted fuelCellGrid fuelCellParams v 0 .fc () 0 ↔
      v.flow 0 .h2 .fc () 0 + (1 / 3 : ℝ) * v.flow 0 .h2 .fc () 1 =
        v.flow 0 .fc .elec () 0 / (2 / 5) + v.flow 0 .fc .elec () 1 / (2 / 5) +
          v.flow 0 .fc .elec () 2 / (2 / 5) + v.flow 0 .fc .elec () 3 / (2 / 5) +
          (v.flow 0 .fc .h2 () 0 + (1 / 3 : ℝ) * v.flow 0 .fc .h2 () 1) := by
  have hh2 : fuelCellGrid.auxActiveSteps .h2 0 = {0, 1} := by
    ext τ
    rw [TemporalGrid.mem_auxActiveSteps_iff, fuelCellGrid_assetSteps_h2, fuelCellGrid_aggAux_eq,
      fuelCell_aggAux_h2_eq]
    fin_cases τ <;> simp
  have helec : fuelCellGrid.auxActiveSteps .elec 0 = {0, 1, 2, 3} := by
    ext τ
    rw [TemporalGrid.mem_auxActiveSteps_iff, fuelCellGrid_assetSteps_elec, fuelCellGrid_aggAux_eq,
      fuelCell_aggAux_elec_eq]
    fin_cases τ <;> simp
  rw [conversionBalanceAt_iff, fuelCellGraphMisprinted_inAssets_fc,
    fuelCellGraphMisprinted_outAssets_fc, Finset.sum_singleton, Finset.sum_pair (by decide),
    hh2, helec, Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, fuelCellGrid_aggAux_eq, fuelCell_aggAux_h2_eq, fuelCell_aggAux_elec_eq,
    fuelCellParams_eff_elec, fuelCellParams_eff_h2]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [add_assoc]

/-- Counterexample showing that `fuelCellGraphMisprinted` (`outAssets .fc = {.elec, .h2}`)
decouples the heat outflow (`efficiency .fc .heat ≠ 0`) and rejects a strictly positive
`fuelCellGraph`-feasible conversion schedule at `p = 0`. -/
theorem erratum_fuelCell_outAssets_mismatch :
    fuelCellGraphMisprinted.outAssets .fc = {.elec, .h2} ∧
    0 ≠ fuelCellParams.efficiency .fc .heat ∧
    ∃ v : DispatchVars FuelCellAsset Unit (Fin 12) Unit,
      (∀ τ : Fin 12, 0 < v.flow 0 .h2 .fc () τ ∧ 0 < v.flow 0 .fc .elec () τ ∧
        0 < v.flow 0 .fc .heat () τ ∧ v.flow 0 .fc .h2 () τ = 0) ∧
      AssetBalanceConstraint fuelCellGraph fuelCellGrid fuelCellParams v ∧
      (∀ p : Fin 3,
        ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0 .fc () p) ∧
      ¬ ConversionBalanceAt fuelCellGraphMisprinted fuelCellGrid fuelCellParams v 0 .fc () 0 := by
  refine ⟨fuelCellGraphMisprinted_outAssets_fc, ?_, ?_⟩
  · rw [fuelCellParams_eff_heat]; norm_num
  let v : DispatchVars FuelCellAsset Unit (Fin 12) Unit :=
    { flow := fun _ a α _ _ ↦
        match a, α with | .h2, .fc => 15 | .fc, .elec => 8 / 5 | .fc, .heat => 4 / 5 | _, _ => 0
      reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
  have hconv :
      ∀ p : Fin 3, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0 .fc () p :=
    (fuelCell_conversion_iff_explicit v 0 ()).mpr
      ⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩
  refine ⟨v, fun τ ↦ by norm_num [v], (fuelCell_assetBalance_iff_conversion v).mpr hconv, hconv, ?_⟩
  rw [fuelCellGraphMisprinted_conversion_p0_iff]
  norm_num [v]

/-- Sharp repair of the fuel-cell output-set discrepancy: `fuelCellGraph.outAssets .fc` equals
`{.elec, .heat}`, and `AssetBalanceConstraint` holds for `v` if and only if the explicit
three-step conversion balance system holds. -/
theorem fuelCell_outAssets_repair
    (v : DispatchVars FuelCellAsset Unit (Fin 12) Unit) :
    fuelCellGraph.outAssets .fc = {.elec, .heat} ∧
    (AssetBalanceConstraint fuelCellGraph fuelCellGrid fuelCellParams v ↔
      (v.flow 0 .h2 .fc () 0 + (1 / 3 : ℝ) * v.flow 0 .h2 .fc () 1 =
        v.flow 0 .fc .elec () 0 / (2 / 5) + v.flow 0 .fc .elec () 1 / (2 / 5) +
          v.flow 0 .fc .elec () 2 / (2 / 5) + v.flow 0 .fc .elec () 3 / (2 / 5) +
          v.flow 0 .fc .heat () 0 / (1 / 5)) ∧
      ((2 / 3 : ℝ) * v.flow 0 .h2 .fc () 1 + (2 / 3 : ℝ) * v.flow 0 .h2 .fc () 2 =
        v.flow 0 .fc .elec () 4 / (2 / 5) + v.flow 0 .fc .elec () 5 / (2 / 5) +
          v.flow 0 .fc .elec () 6 / (2 / 5) + v.flow 0 .fc .elec () 7 / (2 / 5) +
          v.flow 0 .fc .heat () 1 / (1 / 5)) ∧
      ((1 / 3 : ℝ) * v.flow 0 .h2 .fc () 2 + v.flow 0 .h2 .fc () 3 =
        v.flow 0 .fc .elec () 8 / (2 / 5) + v.flow 0 .fc .elec () 9 / (2 / 5) +
          v.flow 0 .fc .elec () 10 / (2 / 5) + v.flow 0 .fc .elec () 11 / (2 / 5) +
          v.flow 0 .fc .heat () 2 / (1 / 5))) :=
  ⟨fuelCellGraph_outAssets_fc,
    (fuelCell_assetBalance_iff_conversion v).trans (fuelCell_conversion_iff_explicit v 0 ())⟩

private lemma sum_Icc_8_11 (f : Fin 12 → ℝ) :
    ∑ τ ∈ Finset.Icc (8 : Fin 12) 11, f τ = f 8 + f 9 + f 10 + f 11 := by
  have hIcc : Finset.Icc (8 : Fin 12) 11 = {8, 9, 10, 11} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Counterexample for the `p = 3` (`2` in 0-based `Fin 3`) fuel-cell balance equation: a strictly
positive `fuelCellGraph`-feasible schedule with `v.flow 0 .h2 .fc () 0 ≠ v.flow 0 .h2 .fc () 2`
refutes the literal step-`0` LHS `(1 / 3) * v.flow 0 .h2 .fc () 0 + v.flow 0 .h2 .fc () 3` while
satisfying exact equality for the repaired `v.flow 0 .h2 .fc () 2` term. -/
theorem erratum_fuelCell_p3_step_mismatch :
    ∃ v : DispatchVars FuelCellAsset Unit (Fin 12) Unit,
      (∀ τ : Fin 12, 0 < v.flow 0 .h2 .fc () τ ∧ 0 < v.flow 0 .fc .elec () τ ∧
        0 < v.flow 0 .fc .heat () τ ∧ v.flow 0 .fc .h2 () τ = 0) ∧
      v.flow 0 .h2 .fc () 0 ≠ v.flow 0 .h2 .fc () 2 ∧
      AssetBalanceConstraint fuelCellGraph fuelCellGrid fuelCellParams v ∧
      (∀ p : Fin 3,
        ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0 .fc () p) ∧
      (1 / 3 : ℝ) * v.flow 0 .h2 .fc () 0 + v.flow 0 .h2 .fc () 3 ≠
        (∑ τ ∈ Finset.Icc (8 : Fin 12) 11, v.flow 0 .fc .elec () τ / (2 / 5)) +
          v.flow 0 .fc .heat () 2 / (1 / 5) ∧
      (1 / 3 : ℝ) * v.flow 0 .h2 .fc () 2 + v.flow 0 .h2 .fc () 3 =
        (∑ τ ∈ Finset.Icc (8 : Fin 12) 11, v.flow 0 .fc .elec () τ / (2 / 5)) +
          v.flow 0 .fc .heat () 2 / (1 / 5) := by
  let v : DispatchVars FuelCellAsset Unit (Fin 12) Unit :=
    { flow := fun _ a α _ τ ↦
        match a, α with
        | .h2, .fc => if τ = 0 then 1 else 3
        | .fc, .elec => if τ.val < 4 then 1 / 10 else 1 / 5
        | .fc, .heat => if τ = 0 then 1 / 5 else 2 / 5
        | _, _ => 0
      reserve := 0, storage := 0, unitsOn := 0, unitsInv := 0 }
  have hconv :
      ∀ p : Fin 3, ConversionBalanceAt fuelCellGraph fuelCellGrid fuelCellParams v 0 .fc () p :=
    (fuelCell_conversion_iff_explicit v 0 ()).mpr
      ⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩
  have hrep : (1 / 3 : ℝ) * v.flow 0 .h2 .fc () 2 + v.flow 0 .h2 .fc () 3 =
      (∑ τ ∈ Finset.Icc (8 : Fin 12) 11, v.flow 0 .fc .elec () τ / (2 / 5)) +
        v.flow 0 .fc .heat () 2 / (1 / 5) := by
    rw [sum_Icc_8_11]
    have h2 := ((fuelCell_conversion_iff_explicit v 0 ()).mp hconv).2.2
    linarith
  refine ⟨v, fun τ ↦ ?_, by norm_num [v], (fuelCell_assetBalance_iff_conversion v).mpr hconv,
    hconv, ?_, hrep⟩
  · refine ⟨?_, ?_, ?_, rfl⟩
    · dsimp [v]; split_ifs <;> norm_num
    · dsimp [v]; split_ifs <;> norm_num
    · dsimp [v]; split_ifs <;> norm_num
  · rw [sum_Icc_8_11]; norm_num [v]

end FuelCellErrata

/-! ### Discrepancy 2: Reserve-requirement inner asset index (Eq. (4)) -/

section ReserveErrata

/-- Two-asset multi-resolution temporal grid for the reserve-requirement example: asset `0` has
steps `{0, 1}` and asset `1` has step `{0}` inside auxiliary step `0`. -/
def reserveTwoGrid : TemporalGrid (Fin 2) Unit (Fin 2) (Fin 1) Unit where
  milestoneYears := {0}; periods := Finset.univ; baseSteps := Finset.univ
  assetSteps | 0 => {0, 1} | 1 => {0}
  auxSteps := Finset.univ; reserves := Finset.univ; upReserves := fun _ ↦ Finset.univ
  downReserves := fun _ ↦ ∅; reserveProviders := fun _ ↦ {0, 1}; prevStep := fun τ ↦ τ - 1
  aggAux | 0 => Matrix.of fun _ _ ↦ 1 | 1 => Matrix.of fun _ τ ↦ if τ = 0 then 1 else 0
  aggBase := fun _ ↦ 1

/-- Numerical parameters for the two-asset reserve network with reserve requirement `R = 2`. -/
def reserveTwoParams : AssetParameters (Fin 2) Unit (Fin 2) (Fin 1) Unit where
  capBound := fun _ ↦ 1; potCap := fun _ _ ↦ 1; prodMax := fun _ _ _ _ ↦ 2; prodMin := 0
  initUnits := fun _ _ ↦ 1; inflow := 0; efficiency := fun _ _ ↦ 1
  reserveReq := fun _ _ _ _ ↦ 2; demand := 0; production := 0; lifetime := 0
  yearWeight := 1; periodWeight := 1; varOpCost := 0; invCost := 0; salvageVal := 0
  interestRate := 0

@[simp] lemma reserveTwoGrid_auxActiveSteps_zero :
    reserveTwoGrid.auxActiveSteps 0 0 = {0, 1} := by
  ext τ
  rw [TemporalGrid.mem_auxActiveSteps_iff]
  fin_cases τ <;> simp [reserveTwoGrid]

@[simp] lemma reserveTwoGrid_auxActiveSteps_one :
    reserveTwoGrid.auxActiveSteps 1 0 = {0} := by
  ext τ
  rw [TemporalGrid.mem_auxActiveSteps_iff]
  fin_cases τ <;> simp [reserveTwoGrid]

/-- Sharp explicit equivalence for the repaired reserve requirement on `reserveTwoGrid` and
`reserveTwoParams`. -/
theorem reserveTwo_req_iff_explicit
    (v : DispatchVars (Fin 2) Unit (Fin 2) Unit) :
    ReserveReqConstraint reserveTwoGrid reserveTwoParams v ↔
      2 ≤ v.reserve 0 0 () () 0 + v.reserve 0 0 () () 1 + v.reserve 0 1 () () 0 := by
  have hpt : ReserveReqAt reserveTwoGrid reserveTwoParams v 0 () () 0 ↔
      2 ≤ v.reserve 0 0 () () 0 + v.reserve 0 0 () () 1 + v.reserve 0 1 () () 0 := by
    rw [reserveReqAt_iff]
    change 2 ≤ ∑ a ∈ ({0, 1} : Finset (Fin 2)),
        ∑ τ ∈ reserveTwoGrid.auxActiveSteps a 0,
          reserveTwoGrid.aggAux a 0 τ * v.reserve 0 a () () τ ↔ _
    rw [Finset.sum_pair (by decide), reserveTwoGrid_auxActiveSteps_zero,
      reserveTwoGrid_auxActiveSteps_one, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp [reserveTwoGrid, add_assoc]
  rw [reserveReqConstraint_iff]
  constructor
  · intro h
    exact hpt.mp (h 0 (Finset.mem_singleton_self 0) () (Finset.mem_univ _) () (Finset.mem_univ _)
      0 (Finset.mem_univ _))
  · intro h y hy r _ k _ p _
    obtain rfl : y = 0 := Finset.mem_singleton.mp hy
    fin_cases p
    exact hpt.mpr h

/-- Counterexample showing why the inner temporal sum in `ReserveReqAt` must use the bound
outer index `a` rather than an unrelated asset index `α`: a strictly positive reserve schedule
satisfies `ReserveReqAt` (and `ReserveReqConstraint`) with equality `2 ≤ 2`, whereas replacing `a`
by `α = 1` drops step `τ = 1` of asset `0` (`1 < 2`) and replacing `a` by `α = 0` introduces
step `1 ∉ reserveTwoGrid.assetSteps 1`. -/
theorem erratum_reserveReq_alpha_mismatch :
    ∃ v : DispatchVars (Fin 2) Unit (Fin 2) Unit,
      (∀ y a r k τ, 0 < v.reserve y a r k τ) ∧
      IsNonnegDomain v ∧
      ReserveReqConstraint reserveTwoGrid reserveTwoParams v ∧
      ReserveReqAt reserveTwoGrid reserveTwoParams v 0 () () 0 ∧
      ¬ (reserveTwoParams.reserveReq 0 () () 0 ≤
          ∑ a ∈ reserveTwoGrid.reserveProviders (),
            ∑ τ ∈ reserveTwoGrid.auxActiveSteps 1 0,
              reserveTwoGrid.aggAux 1 0 τ * v.reserve 0 a () () τ) ∧
      ((1 : Fin 2) ∈ reserveTwoGrid.auxActiveSteps 0 0 ∧
        (1 : Fin 2) ∉ reserveTwoGrid.assetSteps 1) := by
  let v : DispatchVars (Fin 2) Unit (Fin 2) Unit :=
    { flow := 0
      reserve := fun _ a _ _ τ ↦ if a = 0 ∧ τ = 1 then 1 else 1 / 2
      storage := 0, unitsOn := 0, unitsInv := 0 }
  have hpos : ∀ y a r k τ, 0 < v.reserve y a r k τ := fun y a r k τ ↦ by
    dsimp [v]; split_ifs <;> norm_num
  have hnn : IsNonnegDomain v := (isNonnegDomain_iff v).mpr
    ⟨fun y a r k τ ↦ (hpos y a r k τ).le, fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hcon : ReserveReqConstraint reserveTwoGrid reserveTwoParams v :=
    (reserveTwo_req_iff_explicit v).mpr (by norm_num [v])
  have hat : ReserveReqAt reserveTwoGrid reserveTwoParams v 0 () () 0 :=
    (reserveReqConstraint_iff reserveTwoGrid reserveTwoParams v).mp hcon
      0 (Finset.mem_singleton_self 0) () (Finset.mem_univ _) () (Finset.mem_univ _)
      0 (Finset.mem_univ _)
  refine ⟨v, hpos, hnn, hcon, hat, ?_, ?_⟩
  · change ¬ (2 ≤ ∑ a ∈ ({0, 1} : Finset (Fin 2)),
      ∑ τ ∈ reserveTwoGrid.auxActiveSteps 1 0, reserveTwoGrid.aggAux 1 0 τ * v.reserve 0 a () () τ)
    rw [Finset.sum_pair (by decide), reserveTwoGrid_auxActiveSteps_one, Finset.sum_singleton]
    simp only [reserveTwoGrid, Matrix.of_apply, ↓reduceIte, one_mul]
    norm_num [v]
  · simp [reserveTwoGrid]

end ReserveErrata

/-! ### Discrepancy 3: Methane and exports auxiliary block labels (`p = 6, p = 12`) -/

section AuxLabelErrata

private lemma methaneGrid_auxSteps_eq : methaneGrid.auxSteps = Finset.univ := rfl
private lemma exportsGrid_auxSteps_eq : exportsGrid.auxSteps = Finset.univ := rfl

/-- In the methane producer and electricity exports examples, `methaneGrid.auxSteps` and
`exportsGrid.auxSteps` both have cardinality `2` (`Fin 2`), so 1-based hour labels `p = 6` and
`p = 12` (0-based `5` and `11`) lie outside `Fin 2`, while the repaired 2-period equivalences
`methane_production_iff_explicit` and `exports_consumption_iff_explicit` hold over `Fin 2`. -/
theorem erratum_auxStep_label_out_of_range :
    Fintype.card (Fin 2) = 2 ∧
      methaneGrid.auxSteps.card = 2 ∧ exportsGrid.auxSteps.card = 2 ∧
      ¬ (5 < 2) ∧ ¬ (11 < 2) ∧ (∀ p : Fin 2, p = 0 ∨ p = 1) ∧
      (∀ (C : AssetParameters MethaneAsset Unit (Fin 12) (Fin 2) Unit)
          (v : DispatchVars MethaneAsset Unit (Fin 12) Unit) (y : ℕ) (k : Unit),
        (∀ p ∈ methaneGrid.auxSteps,
            ProductionBalanceAt methaneGraph methaneGrid C v y .ch4 k p) ↔
          (v.flow y .ch4 .gt k 0 + v.flow y .ch4 .gt k 1 +
              v.flow y .ch4 .smr k 0 + (1 / 2 : ℝ) * v.flow y .ch4 .smr k 1 ≤
            C.production y .ch4 k 0) ∧
          (v.flow y .ch4 .gt k 2 + v.flow y .ch4 .gt k 3 +
              (1 / 2 : ℝ) * v.flow y .ch4 .smr k 1 + v.flow y .ch4 .smr k 2 ≤
            C.production y .ch4 k 1)) ∧
      (∀ (C : AssetParameters ExportsAsset Unit (Fin 12) (Fin 2) Unit)
          (v : DispatchVars ExportsAsset Unit (Fin 12) Unit) (y : ℕ) (k : Unit),
        (∀ p ∈ exportsGrid.auxSteps,
            ConsumptionBalanceAt exportsGraph exportsGrid C v y .exp k p) ↔
          (v.flow y .n1 .exp k 0 + v.flow y .n1 .exp k 1 + v.flow y .n1 .exp k 2 +
              v.flow y .n1 .exp k 3 + v.flow y .n1 .exp k 4 + v.flow y .n1 .exp k 5 +
              v.flow y .n2 .exp k 0 + (1 / 2 : ℝ) * v.flow y .n2 .exp k 1 ≤
            C.demand y .exp k 0) ∧
          (v.flow y .n1 .exp k 6 + v.flow y .n1 .exp k 7 + v.flow y .n1 .exp k 8 +
              v.flow y .n1 .exp k 9 + v.flow y .n1 .exp k 10 + v.flow y .n1 .exp k 11 +
              (1 / 2 : ℝ) * v.flow y .n2 .exp k 1 + v.flow y .n2 .exp k 2 ≤
            C.demand y .exp k 1)) := by
  refine ⟨Fintype.card_fin 2, ?_, ?_, by omega, by omega, fun p ↦ by fin_cases p <;> simp,
    fun C v y k ↦ ?_, fun C v y k ↦ ?_⟩
  · rw [methaneGrid_auxSteps_eq, Finset.card_univ, Fintype.card_fin]
  · rw [exportsGrid_auxSteps_eq, Finset.card_univ, Fintype.card_fin]
  · rw [methaneGrid_auxSteps_eq]
    simpa only [Finset.mem_univ, forall_true_left] using methane_production_iff_explicit C v y k
  · rw [exportsGrid_auxSteps_eq]
    simpa only [Finset.mem_univ, forall_true_left] using exports_consumption_iff_explicit C v y k

end AuxLabelErrata

end Optimization.Tulipa
