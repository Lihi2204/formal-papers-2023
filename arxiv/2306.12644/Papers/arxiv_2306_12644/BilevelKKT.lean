module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.DualReformulation
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_12644.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Level DRO Collapse, Bilevel KKT Characterization, Big-$M$, and Linearization

Structural analysis of the lower-level microgrid distributionally robust optimization (DRO)
program `(M2)` and the single-level MPEC reformulation `(M3)` for `arXiv:2306.12644` (formalized
under standard Lean axioms):

1. **Collapse of the as-written DRO reformulation (`lower_0`–`lower_4`, `W`, `eta`, `csc1`,
   `csc2`)**: proves that under `IsMPECKKTAsWritten` or `IsMPECKKTRepaired` with `0 < M.nS`,
   dual multipliers collapse to `muDro1 = 0` and `muDro2 = (M.nS : ℝ)⁻¹ > 0`, forcing
   `d.WL = 0`; and proves that unconstrained `d.etaL` allows setting `d.WL = 0` explicitly,
   erasing the empirical sample average term `(∑ s, d.WL i s) / M.nS` from `mgM2ReformObj`.
2. **Convexity, strong convexity in `P^s`, and polyhedral feasibility of `(M2)`**: proves convexity
   of `IsMGLowerFeasible`, `IsM2LinearDRO`, `mgPrimalComponents`, and `mgLinearDROObj`, plus
   `StrongConvexOn` (with modulus `2 * M.mgCostquad i * M.dt ^ 2`) and `StrictConvexOn` in `Ps_i`
   on `EuclideanSpace ℝ (Fin M.nT)`.
3. **Exact QP equivalence, KKT necessity/sufficiency, and `ParamProgram` duality**: embeds each
   microgrid's linear-DRO lower-level problem into `Optimization.IsQPPrimalOpt` and
   `Optimization.Bilevel.ParamProgram`, establishing necessary and sufficient KKT conditions
   (`isLinearDROPrimalOpt_of_isMPECLinearDROKKT`, `exists_linearDRODuals_of_isLinearDROPrimalOpt`),
   sufficiency and weak duality for `IsMPECKKTRepaired`, and simultaneous equivalence with
   `mpccProj`, `wdpProj`, `mdpProj`, `emdpProj`, and `ldrProj`.
4. **Big-$M$ complementarity equivalence (`bigm`)**: proves unconditional soundness of `bigMExact`
   and exact equivalence with `IsCompPair` under upper bounds `a ≤ bigM` and `b ≤ bigM`.
5. **Exact objective linearization (`objective3`)**: derives the algebraic procurement identities
   and exact equalities `isoObjective M x = mpecLinearDROObjective M x y lL mu` (under
   `IsMPECLinearDROKKT`) and `isoObjective M x = mpecObjectiveRepaired M x y d mu` (under
   `IsMPECKKTRepaired` and `IsMPECFeasibleRepaired`).

## Source correspondence

Corresponds to `root.tex` Section III-C (`lower_0`–`lower_4`,
`power_balance_LL`, `solar_energy_bid`, `solar_reserve_bid`) and Section III-D (`ps`–`csc8`,
`bigm`, `objective3`).

## Formalization Notes

Documents the formal consequences of the free shift variable `η_i^l` in `lower_0`–`lower_4`
(`m2ReformAsWritten_dual_collapse`, `m2ReformAsWritten_unbounded_etaL`), establishes exact KKT
optimality for the repaired linear-DRO formulation (`IsMPECLinearDROKKT`), and proves exact
linearized objective identities correcting `objective3`.
-/

public section

namespace Papers.arxiv_2306_12644

open Set
open scoped BigOperators Matrix

/-! ### 1. Collapse of the as-written lower-level DRO reformulation -/

section DROCollapse

private lemma dro_collapse_core {nMG nS : ℕ} (hS : 0 < nS)
    (muDro1 muDro2 : Fin nMG → Fin nS → ℝ) (WL : Fin nMG → Fin nS → ℝ)
    (hW : ∀ i s, (nS : ℝ)⁻¹ - muDro1 i s - muDro2 i s = 0)
    (heta : ∀ i, ∑ s : Fin nS, muDro1 i s = 0)
    (hcsc1 : ∀ i s, 0 ≤ muDro1 i s) (hcsc2 : ∀ i s, IsCompPair (WL i s) (muDro2 i s)) :
    (∀ i s, muDro1 i s = 0) ∧ (∀ i s, muDro2 i s = (nS : ℝ)⁻¹) ∧
      (∀ i s, 0 < muDro2 i s) ∧ (∀ i s, WL i s = 0) := by
  have hmu1_zero : ∀ i s, muDro1 i s = 0 := fun i s ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ hcsc1 i s').mp (heta i) s (Finset.mem_univ s)
  have hmu2_eq : ∀ i s, muDro2 i s = (nS : ℝ)⁻¹ := fun i s ↦ by
    have hw := hW i s; rw [hmu1_zero i s] at hw; linarith
  have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hS
  have hmu2_pos : ∀ i s, 0 < muDro2 i s := fun i s ↦ by rw [hmu2_eq i s]; exact inv_pos.mpr hnS_pos
  have hWL_zero : ∀ i s, WL i s = 0 := fun i s ↦
    (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcsc2 i s)).2.2).resolve_right (hmu2_pos i s).ne'
  exact ⟨hmu1_zero, hmu2_eq, hmu2_pos, hWL_zero⟩

/-- Dual and slack collapse of the as-written KKT system `IsMPECKKTAsWritten`: when `0 < M.nS`,
stationarity in `η^l` and `W^l` together with complementarity forces `μ^{dro1} = 0`,
`μ^{dro2} = N_S⁻¹ > 0`, and `W^l = 0`. -/
theorem m2ReformAsWritten_dual_collapse {M : MarketSpec} (hS : 0 < M.nS)
    {y : MGDecision M.nMG M.nT} {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTAsWritten M y d mu) :
    (∀ i s, mu.muDro1 i s = 0) ∧ (∀ i s, mu.muDro2 i s = (M.nS : ℝ)⁻¹) ∧
      (∀ i s, 0 < mu.muDro2 i s) ∧ (∀ i s, d.WL i s = 0) := by
  rw [isMPECKKTAsWritten_def] at hkkt
  exact dro_collapse_core hS mu.muDro1 mu.muDro2 d.WL
    (fun i s ↦ (hkkt i).2.2.2.2.1 s) (fun i ↦ (hkkt i).2.2.2.2.2.1)
    (fun i s ↦ ((isCompPair_iff _ _).mp ((hkkt i).2.2.2.2.2.2.2.1 s)).2.1)
    (fun i s ↦ (hkkt i).2.2.2.2.2.2.2.2.1 s)

/-- Dual and slack collapse of `IsMPECKKTRepaired`: when `0 < M.nS`, stationarity in `η^l` and
`W^l` together with complementarity forces `μ^{dro1} = 0`, `μ^{dro2} = N_S⁻¹ > 0`, and
`W^l = 0`. -/
theorem m2ReformRepaired_dual_collapse {M : MarketSpec} (hS : 0 < M.nS)
    {y : MGDecision M.nMG M.nT} {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTRepaired M y d mu) :
    (∀ i s, mu.muDro1 i s = 0) ∧ (∀ i s, mu.muDro2 i s = (M.nS : ℝ)⁻¹) ∧
      (∀ i s, 0 < mu.muDro2 i s) ∧ (∀ i s, d.WL i s = 0) := by
  rw [isMPECKKTRepaired_def] at hkkt
  exact dro_collapse_core hS mu.muDro1 mu.muDro2 d.WL
    (fun i s ↦ (hkkt i).2.2.2.2.1 s) (fun i ↦ (hkkt i).2.2.2.2.2.1)
    (fun i s ↦ ((isCompPair_iff _ _).mp ((hkkt i).2.2.2.2.2.2.2.1 s)).2.1)
    (fun i s ↦ (hkkt i).2.2.2.2.2.2.2.2.1 s)

/-- Increasing the shift auxiliary variable `η_i^l` preserves `IsM2ReformAsWritten`, showing that
`η_i^l` is unbounded above in the as-written lower-level constraints. -/
theorem isM2ReformAsWritten_mono_etaL {M : MarketSpec} {i : Fin M.nMG} {Rup_i : Fin M.nT → ℝ}
    {d : DROAux M.nMG M.nS} (hd : IsM2ReformAsWritten M i Rup_i d) {eta : ℝ}
    (heta : d.etaL i ≤ eta) :
    IsM2ReformAsWritten M i Rup_i ⟨d.lL, Function.update d.etaL i eta, d.WL⟩ := by
  rw [isM2ReformAsWritten_def] at hd ⊢
  refine ⟨fun s ↦ ?_, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  have hs := hd.1 s; simp only [Function.update_self]; linarith

/-- Because `η_i^l` is unconstrained in `IsM2ReformAsWritten`, any feasible auxiliary vector `d`
can be replaced by `d'` with `d'.lL i = d.lL i`, `d'.WL i s = 0`, and `η_i^l` chosen above the
maximum sample loss, erasing `(∑ s, WL_i s) / N_S` and never increasing `mgM2ReformObj`. -/
theorem m2ReformAsWritten_unbounded_etaL {M : MarketSpec} (hS : 0 < M.nS) (i : Fin M.nMG)
    (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) {d : DROAux M.nMG M.nS}
    (hd : IsM2ReformAsWritten M i Rup_i d) :
    ∃ d' : DROAux M.nMG M.nS,
      d'.lL i = d.lL i ∧ (∀ s : Fin M.nS, d'.WL i s = 0) ∧ IsM2ReformAsWritten M i Rup_i d' ∧
      mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d'.lL i) (d'.WL i) =
        mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + M.nu * d.lL i ∧
      mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d'.lL i) (d'.WL i) ≤
        mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d.lL i) (d.WL i) := by
  have hne : (Finset.univ : Finset (Fin M.nS)).Nonempty := ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  let phi : Fin M.nS → ℝ := fun s ↦ M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i
  let d' : DROAux M.nMG M.nS := ⟨d.lL, fun _ ↦ Finset.univ.sup' hne phi, fun _ _ ↦ 0⟩
  rw [isM2ReformAsWritten_def] at hd
  refine ⟨d', rfl, fun _ ↦ rfl, ?_, by rw [mgM2ReformObj_def]; simp [d'], ?_⟩
  · rw [isM2ReformAsWritten_def]
    refine ⟨fun s ↦ ?_, fun _ ↦ le_rfl, hd.2.2.1, hd.2.2.2⟩
    have hle : phi s ≤ Finset.univ.sup' hne phi := Finset.le_sup' phi (Finset.mem_univ s)
    dsimp [d', phi] at hle ⊢; linarith
  · rw [mgM2ReformObj_def, mgM2ReformObj_def]
    have hWL_sum_nn : 0 ≤ (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun s _ ↦ hd.2.1 s) (Nat.cast_nonneg _)
    simp only [d', Finset.sum_const_zero, zero_div, add_zero]; linarith

/-- Without any prior auxiliary record, whenever `0 < M.nS`, picking `η_i^l` as the maximum
samplewise reserve loss and `l_i^l` as the maximum absolute samplewise loss yields a feasible
`IsM2ReformAsWritten` point with `W_i^l = 0`, collapsing `mgM2ReformObj` to
`mgPrimalComponents + M.nu * d.lL i`. -/
theorem exists_isM2ReformAsWritten_zero_WL {M : MarketSpec} (hS : 0 < M.nS) (i : Fin M.nMG)
    (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) :
    ∃ d : DROAux M.nMG M.nS,
      (∀ s : Fin M.nS, d.WL i s = 0) ∧
      d.lL i = Finset.univ.sup' ⟨⟨0, hS⟩, Finset.mem_univ _⟩
        (fun s : Fin M.nS ↦ |M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i|) ∧
      IsM2ReformAsWritten M i Rup_i d ∧
      mgM2ReformObj M i piR_i piE_i Ps_i Pex_i Rup_i (d.lL i) (d.WL i) =
        mgPrimalComponents M i piR_i piE_i Ps_i Pex_i Rup_i + M.nu * d.lL i := by
  have hne : (Finset.univ : Finset (Fin M.nS)).Nonempty := ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  let phi : Fin M.nS → ℝ := fun s ↦ M.dt * (∑ t : Fin M.nT, M.samples s t * Rup_i t) * M.voll i
  let d : DROAux M.nMG M.nS :=
    ⟨fun _ ↦ Finset.univ.sup' hne (fun s ↦ |phi s|), fun _ ↦ Finset.univ.sup' hne phi, fun _ _ ↦ 0⟩
  refine ⟨d, fun _ ↦ rfl, rfl, (isM2ReformAsWritten_def _ _ _ _).mpr
    ⟨fun s ↦ by have h := Finset.le_sup' phi (Finset.mem_univ s); dsimp [d, phi] at h ⊢; linarith,
     fun _ ↦ le_rfl,
     fun s ↦ by
       have h := (abs_le.mp (Finset.le_sup' (fun s' ↦ |phi s'|) (Finset.mem_univ s))).1
       dsimp [d, phi] at h ⊢; linarith,
     fun s ↦ by
       have h := (abs_le.mp (Finset.le_sup' (fun s' ↦ |phi s'|) (Finset.mem_univ s))).2
       dsimp [d, phi] at h ⊢; linarith⟩, by rw [mgM2ReformObj_def]; simp [d]⟩

end DROCollapse

/-! ### 2. Convexity, strong convexity in `P^s`, and polyhedral feasibility of `(M2)` -/

section ConvexityAndStrongConvexity

private lemma convex_comb_le {a b x1 x2 bound : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : x1 ≤ bound) (h2 : x2 ≤ bound) : a * x1 + b * x2 ≤ bound := by
  have hsum : a * bound + b * bound = bound := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

private lemma le_convex_comb {a b bound x1 x2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : bound ≤ x1) (h2 : bound ≤ x2) : bound ≤ a * x1 + b * x2 := by
  have hsum : a * bound + b * bound = bound := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Coordinatewise bound characterization of the linear 1-Wasserstein DRO constraint
`IsM2LinearDRO M i Rup_i lL_i`. -/
theorem isM2LinearDRO_iff_bounds (M : MarketSpec) (i : Fin M.nMG) (Rup_i : Fin M.nT → ℝ)
    (lL_i : ℝ) :
    IsM2LinearDRO M i Rup_i lL_i ↔
      0 ≤ lL_i ∧
        ∀ t : Fin M.nT, -lL_i ≤ M.dt * Rup_i t * M.voll i ∧ M.dt * Rup_i t * M.voll i ≤ lL_i := by
  rw [isM2LinearDRO_iff, PiLp.norm_toLp]
  refine ⟨fun hnorm ↦ ?_, fun ⟨hlL_nn, hbounds⟩ ↦ ?_⟩
  · have hlL_nn : 0 ≤ lL_i := (norm_nonneg _).trans hnorm
    exact ⟨hlL_nn, fun t ↦ abs_le.mp ((pi_norm_le_iff_of_nonneg hlL_nn).mp hnorm t)⟩
  · refine (pi_norm_le_iff_of_nonneg hlL_nn).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs]; exact abs_le.mpr (hbounds t)

/-- When `0 < M.nT`, nonnegativity `0 ≤ lL_i` is implied automatically by the symmetric linear
bounds `-lL_i ≤ Δt R_t^{up} V_i ≤ lL_i`. -/
theorem isM2LinearDRO_iff_bounds_of_pos (M : MarketSpec) (hnT : 0 < M.nT) (i : Fin M.nMG)
    (Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    IsM2LinearDRO M i Rup_i lL_i ↔
      ∀ t : Fin M.nT, -lL_i ≤ M.dt * Rup_i t * M.voll i ∧ M.dt * Rup_i t * M.voll i ≤ lL_i := by
  rw [isM2LinearDRO_iff_bounds]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [(h ⟨0, hnT⟩).1, (h ⟨0, hnT⟩).2], h⟩⟩

/-- The lower-level primal feasible set `{ (Ps_i, Pex_i, Rup_i) | IsMGLowerFeasible }` is
convex. -/
theorem convex_isMGLowerFeasible (M : MarketSpec) (i : Fin M.nMG) :
    Convex ℝ
      {z : (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × (Fin M.nT → ℝ) |
        IsMGLowerFeasible M i z.1 z.2.1 z.2.2} := by
  rintro ⟨Ps1, Pex1, Rup1⟩ h1 ⟨Ps2, Pex2, Rup2⟩ h2 a b ha hb hab
  rw [mem_ofPred_eq, isMGLowerFeasible_iff] at h1 h2 ⊢; dsimp only at h1 h2
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · change a * Pex1 t + b * Pex2 t + (a * Ps1 t + b * Ps2 t) = M.mgNetLoad t i
    calc _ = a * (Pex1 t + Ps1 t) + b * (Pex2 t + Ps2 t) := by ring
      _ = M.mgNetLoad t i := by rw [h1.1 t, h2.1 t, ← add_mul, hab, one_mul]
  · exact le_convex_comb ha hb hab (h1.2.1 t).1 (h2.2.1 t).1
  · exact convex_comb_le ha hb hab (h1.2.1 t).2 (h2.2.1 t).2
  · exact le_convex_comb ha hb hab (h1.2.2 t).1 (h2.2.2 t).1
  · change a * Rup1 t + b * Rup2 t ≤ M.gamma * (a * Ps1 t + b * Ps2 t)
    linarith [mul_le_mul_of_nonneg_left (h1.2.2 t).2 ha, mul_le_mul_of_nonneg_left (h2.2.2 t).2 hb]

/-- The linear 1-Wasserstein DRO epigraph `{ (Rup_i, lL_i) | IsM2LinearDRO M i Rup_i lL_i }` is
convex. -/
theorem convex_isM2LinearDRO (M : MarketSpec) (i : Fin M.nMG) :
    Convex ℝ {z : (Fin M.nT → ℝ) × ℝ | IsM2LinearDRO M i z.1 z.2} := by
  rintro ⟨Rup1, l1⟩ h1 ⟨Rup2, l2⟩ h2 a b ha hb hab
  rw [mem_ofPred_eq, isM2LinearDRO_iff_bounds] at h1 h2 ⊢; dsimp only at h1 h2
  refine ⟨by change 0 ≤ a * l1 + b * l2; exact le_convex_comb ha hb hab h1.1 h2.1, fun t ↦ ⟨?_, ?_⟩⟩
  · change -(a * l1 + b * l2) ≤ M.dt * (a * Rup1 t + b * Rup2 t) * M.voll i
    linarith [mul_le_mul_of_nonneg_left (h1.2 t).1 ha, mul_le_mul_of_nonneg_left (h2.2 t).1 hb]
  · change M.dt * (a * Rup1 t + b * Rup2 t) * M.voll i ≤ a * l1 + b * l2
    linarith [mul_le_mul_of_nonneg_left (h1.2 t).2 ha, mul_le_mul_of_nonneg_left (h2.2 t).2 hb]

/-- The combined lower-level feasible set `{ (Ps_i, Pex_i, Rup_i, lL_i) | IsMGLowerFeasible ∧
IsM2LinearDRO }` is convex. -/
theorem convex_isMGLowerAndLinearDROFeasible (M : MarketSpec) (i : Fin M.nMG) :
    Convex ℝ
      {z : (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × ℝ |
        IsMGLowerFeasible M i z.1 z.2.1 z.2.2.1 ∧ IsM2LinearDRO M i z.2.2.1 z.2.2.2} := by
  rintro ⟨Ps1, Pex1, Rup1, l1⟩ hz1 ⟨Ps2, Pex2, Rup2, l2⟩ hz2 a b ha hb hab
  exact ⟨@convex_isMGLowerFeasible M i (Ps1, Pex1, Rup1) hz1.1 (Ps2, Pex2, Rup2) hz2.1 a b ha hb
      hab,
    @convex_isM2LinearDRO M i (Rup1, l1) hz1.2 (Rup2, l2) hz2.2 a b ha hb hab⟩

/-- For `0 ≤ M.mgCostquad i`, `mgPrimalComponents M i piR_i piE_i` is convex on `Set.univ` in
`(Ps_i, Pex_i, Rup_i)`. -/
theorem convexOn_mgPrimalComponents (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 ≤ M.mgCostquad i) (piR_i piE_i : ℝ) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × (Fin M.nT → ℝ) ↦
        mgPrimalComponents M i piR_i piE_i z.1 z.2.1 z.2.2) := by
  refine ⟨convex_univ, fun ⟨Ps1, Pex1, Rup1⟩ _ ⟨Ps2, Pex2, Rup2⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [mgPrimalComponents_def, smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hsq : (a * Ps1 t + b * Ps2 t) ^ 2 ≤ a * (Ps1 t) ^ 2 + b * (Ps2 t) ^ 2 := by
    have hdiff : a * (Ps1 t) ^ 2 + b * (Ps2 t) ^ 2 - (a * Ps1 t + b * Ps2 t) ^ 2 =
        a * b * (Ps1 t - Ps2 t) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; ring
    linarith [show 0 ≤ a * b * (Ps1 t - Ps2 t) ^ 2 by positivity]
  have hquad_term := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ M.mgCostquad i * M.dt ^ 2)
  change M.mgCostquad i * (M.dt * (a * Ps1 t + b * Ps2 t)) ^ 2 +
      M.dt * M.mgCostRes i * (a * Rup1 t + b * Rup2 t) +
      M.dt * piE_i * (a * Pex1 t + b * Pex2 t) - M.dt * piR_i * (a * Rup1 t + b * Rup2 t) ≤
    a * (M.mgCostquad i * (M.dt * Ps1 t) ^ 2 + M.dt * M.mgCostRes i * Rup1 t +
        M.dt * piE_i * Pex1 t - M.dt * piR_i * Rup1 t) +
      b * (M.mgCostquad i * (M.dt * Ps2 t) ^ 2 + M.dt * M.mgCostRes i * Rup2 t +
        M.dt * piE_i * Pex2 t - M.dt * piR_i * Rup2 t)
  linarith

/-- For `0 ≤ M.mgCostquad i`, `mgLinearDROObj M i piR_i piE_i` is convex on `Set.univ` in
`(Ps_i, Pex_i, Rup_i, lL_i)`. -/
theorem convexOn_mgLinearDROObj (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 ≤ M.mgCostquad i) (piR_i piE_i : ℝ) :
    ConvexOn ℝ Set.univ
      (fun z : (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × (Fin M.nT → ℝ) × ℝ ↦
        mgLinearDROObj M i piR_i piE_i z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hbase := convexOn_mgPrimalComponents M i hquad piR_i piE_i
  refine ⟨convex_univ, fun ⟨Ps1, Pex1, Rup1, l1⟩ _ ⟨Ps2, Pex2, Rup2, l2⟩ _ a b ha hb hab ↦ ?_⟩
  have h1 := hbase.2 (mem_univ (Ps1, Pex1, Rup1)) (mem_univ (Ps2, Pex2, Rup2)) ha hb hab
  simp only [mgLinearDROObj_def, underDeliveredReserve_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  have hdro : M.nu * (a * l1 + b * l2) + (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS,
        M.voll i * (∑ t : Fin M.nT, M.dt * M.samples s t * (a * Rup1 t + b * Rup2 t)) =
      a * (M.nu * l1 + (M.nS : ℝ)⁻¹ *
          ∑ s : Fin M.nS, M.voll i * (∑ t : Fin M.nT, M.dt * M.samples s t * Rup1 t)) +
        b * (M.nu * l2 + (M.nS : ℝ)⁻¹ *
          ∑ s : Fin M.nS, M.voll i * (∑ t : Fin M.nT, M.dt * M.samples s t * Rup2 t)) := by
    have hunder : ∀ s : Fin M.nS, ∑ t : Fin M.nT, M.dt * M.samples s t * (a * Rup1 t + b * Rup2 t) =
        a * (∑ t : Fin M.nT, M.dt * M.samples s t * Rup1 t) +
          b * (∑ t : Fin M.nT, M.dt * M.samples s t * Rup2 t) := fun s ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hunder, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  linarith

/-- In the flexible-generation vector `Ps_i : EuclideanSpace ℝ (Fin M.nT)`,
`mgPrimalComponents M i piR_i piE_i Ps_i.ofLp Pex_i Rup_i` is strongly convex on `Set.univ` with
modulus `2 * M.mgCostquad i * M.dt ^ 2`. -/
theorem strongConvexOn_mgPrimal_Ps (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Pex_i Rup_i : Fin M.nT → ℝ) :
    StrongConvexOn Set.univ (2 * M.mgCostquad i * M.dt ^ 2)
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
        mgPrimalComponents M i piR_i piE_i Ps_i.ofLp Pex_i Rup_i) := by
  rw [strongConvexOn_iff_convex]
  let c : ℝ :=
    ∑ t : Fin M.nT,
      (M.dt * M.mgCostRes i * Rup_i t + M.dt * piE_i * Pex_i t - M.dt * piR_i * Rup_i t)
  have heq :
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
          mgPrimalComponents M i piR_i piE_i Ps_i.ofLp Pex_i Rup_i -
            2 * M.mgCostquad i * M.dt ^ 2 / 2 * ‖Ps_i‖ ^ 2) = fun _ ↦ c := by
    ext Ps_i
    rw [mgPrimalComponents_def, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hquad : ∑ t : Fin M.nT, M.mgCostquad i * (M.dt * Ps_i.ofLp t) ^ 2 =
        (2 * M.mgCostquad i * M.dt ^ 2 / 2) * ∑ t : Fin M.nT, (Ps_i.ofLp t) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    change _ + _ + _ - _ - _ = c
    rw [hquad]; dsimp [c]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [heq]; exact convexOn_const c convex_univ

/-- When `0 < M.mgCostquad i` and `0 < M.dt`, `mgPrimalComponents` is strictly convex in
`Ps_i : EuclideanSpace ℝ (Fin M.nT)`. -/
theorem strictConvexOn_mgPrimal_Ps (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 < M.mgCostquad i) (hdt : 0 < M.dt) (piR_i piE_i : ℝ)
    (Pex_i Rup_i : Fin M.nT → ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
        mgPrimalComponents M i piR_i piE_i Ps_i.ofLp Pex_i Rup_i) :=
  (strongConvexOn_mgPrimal_Ps M i piR_i piE_i Pex_i Rup_i).strictConvexOn (by positivity)

/-- After eliminating `Pex_i t = M.mgNetLoad t i - Ps_i t`, `mgLinearDROObj` is strongly convex
in `Ps_i : EuclideanSpace ℝ (Fin M.nT)` with modulus `2 * M.mgCostquad i * M.dt ^ 2`. -/
theorem strongConvexOn_mgLinearDRO_eliminated_Ps (M : MarketSpec) (i : Fin M.nMG)
    (piR_i piE_i : ℝ) (Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    StrongConvexOn Set.univ (2 * M.mgCostquad i * M.dt ^ 2)
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
        mgLinearDROObj M i piR_i piE_i Ps_i.ofLp (fun t ↦ M.mgNetLoad t i - Ps_i.ofLp t) Rup_i
          lL_i) := by
  rw [strongConvexOn_iff_convex]
  let L : EuclideanSpace ℝ (Fin M.nT) → ℝ :=
    fun Ps_i ↦ -(M.dt * piE_i * ∑ t : Fin M.nT, Ps_i.ofLp t)
  let c : ℝ :=
    (∑ t : Fin M.nT,
        (M.dt * M.mgCostRes i * Rup_i t + M.dt * piE_i * M.mgNetLoad t i -
          M.dt * piR_i * Rup_i t)) +
      M.nu * lL_i +
      (M.nS : ℝ)⁻¹ * ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s)
  have heq :
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
          mgLinearDROObj M i piR_i piE_i Ps_i.ofLp (fun t ↦ M.mgNetLoad t i - Ps_i.ofLp t)
              Rup_i lL_i -
            2 * M.mgCostquad i * M.dt ^ 2 / 2 * ‖Ps_i‖ ^ 2) = fun Ps_i ↦ L Ps_i + c := by
    ext Ps_i
    rw [mgLinearDROObj_def, mgPrimalComponents_def, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsplit :
        ∑ t : Fin M.nT,
            (M.mgCostquad i * (M.dt * Ps_i.ofLp t) ^ 2 + M.dt * M.mgCostRes i * Rup_i t +
              M.dt * piE_i * (M.mgNetLoad t i - Ps_i.ofLp t) - M.dt * piR_i * Rup_i t) =
          (2 * M.mgCostquad i * M.dt ^ 2 / 2) * ∑ t : Fin M.nT, (Ps_i.ofLp t) ^ 2 + L Ps_i +
            ∑ t : Fin M.nT,
              (M.dt * M.mgCostRes i * Rup_i t + M.dt * piE_i * M.mgNetLoad t i -
                M.dt * piR_i * Rup_i t) := by
      have hq : (2 * M.mgCostquad i * M.dt ^ 2 / 2) * ∑ t : Fin M.nT, (Ps_i.ofLp t) ^ 2 =
          ∑ t : Fin M.nT, M.mgCostquad i * (M.dt * Ps_i.ofLp t) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hl : L Ps_i = ∑ t : Fin M.nT, -(M.dt * piE_i * Ps_i.ofLp t) := by
        dsimp [L]; rw [Finset.mul_sum, Finset.sum_neg_distrib]
      rw [hq, hl, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsplit]; dsimp [c]; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hL : L (a • x + b • y) = a * L x + b * L y := by
    simp [L, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  change L (a • x + b • y) + c ≤ a * (L x + c) + b * (L y + c); linarith

/-- When `0 < M.mgCostquad i` and `0 < M.dt`, the eliminated linear-DRO objective is strictly
convex in `Ps_i : EuclideanSpace ℝ (Fin M.nT)`. -/
theorem strictConvexOn_mgLinearDRO_eliminated_Ps (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 < M.mgCostquad i) (hdt : 0 < M.dt) (piR_i piE_i : ℝ)
    (Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun Ps_i : EuclideanSpace ℝ (Fin M.nT) ↦
        mgLinearDROObj M i piR_i piE_i Ps_i.ofLp (fun t ↦ M.mgNetLoad t i - Ps_i.ofLp t) Rup_i
          lL_i) :=
  (strongConvexOn_mgLinearDRO_eliminated_Ps M i piR_i piE_i Rup_i lL_i).strictConvexOn
    (by positivity)

end ConvexityAndStrongConvexity

/-! ### 3. QP formulation, exact KKT necessity/sufficiency, and `ParamProgram` duality -/

section QPEquivalenceAndKKT

/-- Variable index type `(Ps_i, Pex_i, Rup_i, lL_i)` for microgrid `i`'s lower-level QP. -/
abbrev MGQPVar (nT : ℕ) : Type := (Fin 3 × Fin nT) ⊕ Unit

/-- Constraint index type (8 blocks indexed over `Fin nT`) for microgrid `i`'s lower-level QP. -/
abbrev MGQPCon (nT : ℕ) : Type := Fin 8 × Fin nT

/-- Packing `(Ps_i, Pex_i, Rup_i, lL_i)` into a single vector on `MGQPVar nT`. -/
@[expose] def mgQPVec {nT : ℕ} (Ps_i Pex_i Rup_i : Fin nT → ℝ) (lL_i : ℝ) : MGQPVar nT → ℝ
  | Sum.inl (c, t) => if c = 0 then Ps_i t else if c = 1 then Pex_i t else Rup_i t
  | Sum.inr () => lL_i

/-- Diagonal quadratic Hessian `H` for microgrid `i`'s linear-DRO QP. -/
@[expose] def mgQPHessian (M : MarketSpec) (i : Fin M.nMG) :
    Matrix (MGQPVar M.nT) (MGQPVar M.nT) ℝ :=
  Matrix.diagonal fun x ↦
    match x with
    | Sum.inl (c, _) => if c = 0 then 2 * M.mgCostquad i * M.dt ^ 2 else 0
    | Sum.inr () => 0

/-- Linear objective gradient `g` for microgrid `i`'s linear-DRO QP. -/
@[expose] noncomputable def mgQPGrad (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ) :
    MGQPVar M.nT → ℝ
  | Sum.inl (c, t) =>
      if c = 0 then 0
      else if c = 1 then M.dt * piE_i
      else
        M.dt * (M.mgCostRes i - piR_i) +
          (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t)
  | Sum.inr () => M.nu

/-- Constraint matrix `A` for microgrid `i`'s linear-DRO QP (`A p ≤ b`). -/
@[expose] def mgQPMat (M : MarketSpec) (i : Fin M.nMG) :
    Matrix (MGQPCon M.nT) (MGQPVar M.nT) ℝ :=
  Matrix.of fun (r, t) x ↦
    match x with
    | Sum.inl (c, t') =>
        if t = t' then
          if r = 0 then (if c = 0 ∨ c = 1 then 1 else 0)
          else if r = 1 then (if c = 0 ∨ c = 1 then -1 else 0)
          else if r = 2 then (if c = 0 then -1 else 0)
          else if r = 3 then (if c = 0 then 1 else 0)
          else if r = 4 then (if c = 2 then -1 else 0)
          else if r = 5 then (if c = 0 then -M.gamma else if c = 2 then 1 else 0)
          else if r = 6 then (if c = 2 then -(M.dt * M.voll i) else 0)
          else (if c = 2 then M.dt * M.voll i else 0)
        else 0
    | Sum.inr () => if r = 6 ∨ r = 7 then -1 else 0

/-- Right-hand side vector `b` for microgrid `i`'s linear-DRO QP (`A p ≤ b`). -/
@[expose] def mgQPRHS (M : MarketSpec) (i : Fin M.nMG) : MGQPCon M.nT → ℝ
  | (r, t) =>
      if r = 0 then M.mgNetLoad t i else if r = 1 then -M.mgNetLoad t i
      else if r = 2 then M.psMin else if r = 3 then M.psMax else 0

private lemma mgQPVec_unpack {nT : ℕ} (q : MGQPVar nT → ℝ) :
    q = mgQPVec (fun t ↦ q (Sum.inl (0, t))) (fun t ↦ q (Sum.inl (1, t)))
      (fun t ↦ q (Sum.inl (2, t))) (q (Sum.inr ())) := by
  ext x; rcases x with ⟨c, t⟩ | ⟨⟩
  · fin_cases c <;> simp [mgQPVec]
  · rfl

/-- The QP Hessian `mgQPHessian M i` is always symmetric. -/
theorem isSymm_mgQPHessian (M : MarketSpec) (i : Fin M.nMG) : (mgQPHessian M i).IsSymm := by
  change (Matrix.diagonal fun x : MGQPVar M.nT ↦ match x with
    | Sum.inl (c, _) => if c = 0 then 2 * M.mgCostquad i * M.dt ^ 2 else 0
    | Sum.inr () => 0).IsSymm
  exact Matrix.isSymm_diagonal _

/-- When `0 ≤ M.mgCostquad i`, the QP Hessian `mgQPHessian M i` is positive semidefinite. -/
theorem posSemidef_mgQPHessian (M : MarketSpec) (i : Fin M.nMG) (hquad : 0 ≤ M.mgCostquad i) :
    (mgQPHessian M i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact isSymm_mgQPHessian M i)
    fun x ↦ ?_
  simp only [mgQPHessian, Matrix.mulVec_diagonal, star_trivial, dotProduct]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  have hd : 0 ≤ match y with
      | Sum.inl (c, _) => if c = 0 then 2 * M.mgCostquad i * M.dt ^ 2 else 0
      | Sum.inr () => 0 := by
    rcases y with ⟨c, _⟩ | ⟨⟩
    · dsimp only; split_ifs <;> positivity
    · exact le_rfl
  calc 0 ≤ x y * x y * _ := mul_nonneg (mul_self_nonneg (x y)) hd
    _ = x y * (_ * x y) := by ring

private lemma mgQPHessian_mulVec_apply (M : MarketSpec) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    (∀ t : Fin M.nT,
      (mgQPHessian M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (Sum.inl (0, t)) =
        2 * M.dt ^ 2 * M.mgCostquad i * Ps_i t) ∧
    (∀ t : Fin M.nT,
      (mgQPHessian M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (Sum.inl (1, t)) = 0) ∧
    (∀ t : Fin M.nT,
      (mgQPHessian M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (Sum.inl (2, t)) = 0) ∧
    (mgQPHessian M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (Sum.inr ()) = 0 := by
  simp only [mgQPHessian, Matrix.mulVec_diagonal]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · dsimp only [mgQPVec]; simp only [Fin.isValue, ↓reduceIte]; ring
  · dsimp only [mgQPVec]; simp
  · dsimp only [mgQPVec]; simp
  · simp

/-- Exact equality between `Optimization.qpObj` on `(mgQPHessian, mgQPGrad)` and
`mgLinearDROObj`. -/
theorem qpObj_mgQP_eq (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i piR_i piE_i)
        (mgQPVec Ps_i Pex_i Rup_i lL_i) =
      mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i := by
  rw [Optimization.qpObj_def, mgLinearDROObj_def, mgPrimalComponents_def]
  have hhmv := mgQPHessian_mulVec_apply M i Ps_i Pex_i Rup_i lL_i
  have hgrad_dot :
      mgQPGrad M i piR_i piE_i ⬝ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i =
        (∑ t : Fin M.nT,
          (M.dt * M.mgCostRes i * Rup_i t + M.dt * piE_i * Pex_i t - M.dt * piR_i * Rup_i t)) +
          M.nu * lL_i + (M.nS : ℝ)⁻¹ *
            ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s) := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h2 : ∑ t : Fin M.nT, mgQPGrad M i piR_i piE_i (Sum.inl (2, t)) *
          mgQPVec Ps_i Pex_i Rup_i lL_i (Sum.inl (2, t)) =
        (∑ t : Fin M.nT, (M.dt * M.mgCostRes i * Rup_i t - M.dt * piR_i * Rup_i t)) +
          (M.nS : ℝ)⁻¹ *
            ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M Rup_i (M.samples s) := by
      have hterm : ∀ t : Fin M.nT, mgQPGrad M i piR_i piE_i (Sum.inl (2, t)) *
            mgQPVec Ps_i Pex_i Rup_i lL_i (Sum.inl (2, t)) =
          (M.dt * M.mgCostRes i * Rup_i t - M.dt * piR_i * Rup_i t) +
            (M.nS : ℝ)⁻¹ * M.voll i * ∑ s : Fin M.nS, M.dt * M.samples s t * Rup_i t := fun t ↦ by
        simp only [mgQPGrad, mgQPVec, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [add_mul, mul_assoc ((M.nS : ℝ)⁻¹ * M.voll i * M.dt) _ (Rup_i t),
          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun s _ ↦ by ring)
      simp_rw [hterm, Finset.sum_add_distrib, underDeliveredReserve_apply]
      refine congrArg (_ + ·) ?_; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    simp only [mgQPGrad, mgQPVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, Fintype.sum_unique] at *
    rw [h2]
    have hcomb : (∑ t : Fin M.nT, M.dt * piE_i * Pex_i t) +
          ∑ t : Fin M.nT, (M.dt * M.mgCostRes i * Rup_i t - M.dt * piR_i * Rup_i t) =
        ∑ t : Fin M.nT, (M.dt * M.mgCostRes i * Rup_i t + M.dt * piE_i * Pex_i t -
          M.dt * piR_i * Rup_i t) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    linarith [hcomb]
  have hquad_dot : (1 / 2 : ℝ) * (mgQPVec Ps_i Pex_i Rup_i lL_i ⬝ᵥ
        (mgQPHessian M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i)) =
      ∑ t : Fin M.nT, M.mgCostquad i * (M.dt * Ps_i t) ^ 2 := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [hhmv.1, hhmv.2.1, hhmv.2.2.1, hhmv.2.2.2, mul_zero, Finset.sum_const_zero, add_zero,
      mgQPVec, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hgrad_dot, hquad_dot]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma mgQPMat_mulVec_apply (M : MarketSpec) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) (r : Fin 8) (t : Fin M.nT) :
    (mgQPMat M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (r, t) =
      if r = 0 then Ps_i t + Pex_i t else if r = 1 then -(Ps_i t + Pex_i t)
      else if r = 2 then -Ps_i t else if r = 3 then Ps_i t
      else if r = 4 then -Rup_i t else if r = 5 then -M.gamma * Ps_i t + Rup_i t
      else if r = 6 then -(M.dt * Rup_i t * M.voll i + lL_i)
      else M.dt * Rup_i t * M.voll i - lL_i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [mgQPMat, Matrix.of_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mgQPVec,
    Fin.isValue, Fin.reduceEq, ite_mul, zero_mul, Fintype.sum_unique]
  fin_cases r <;> simp <;> ring

private lemma sum_ite_eq_mul_apply {n : ℕ} (t : Fin n) (c : ℝ) (g : Fin n → ℝ) :
    (∑ t' : Fin n, (if t' = t then c else 0) * g t') = c * g t := by
  simp [ite_mul, zero_mul]

private lemma mgQPMat_transpose_mulVec_apply (M : MarketSpec) (i : Fin M.nMG)
    (lam : MGQPCon M.nT → ℝ) :
    (∀ t : Fin M.nT, ((mgQPMat M i)ᵀ *ᵥ lam) (Sum.inl (0, t)) =
      (lam (0, t) - lam (1, t)) - lam (2, t) + lam (3, t) - M.gamma * lam (5, t)) ∧
    (∀ t : Fin M.nT, ((mgQPMat M i)ᵀ *ᵥ lam) (Sum.inl (1, t)) = lam (0, t) - lam (1, t)) ∧
    (∀ t : Fin M.nT, ((mgQPMat M i)ᵀ *ᵥ lam) (Sum.inl (2, t)) =
      M.dt * M.voll i * (lam (7, t) - lam (6, t)) - lam (4, t) + lam (5, t)) ∧
    ((mgQPMat M i)ᵀ *ᵥ lam) (Sum.inr ()) = -(∑ t : Fin M.nT, (lam (6, t) + lam (7, t))) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight]
    dsimp only [Matrix.transpose_apply, mgQPMat, Matrix.of_apply]
    simp only [Fin.isValue, Fin.reduceEq, or_false, ↓reduceIte]
    simp_rw [sum_ite_eq_mul_apply]; ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight]
    dsimp only [Matrix.transpose_apply, mgQPMat, Matrix.of_apply]
    simp only [Fin.isValue, Fin.reduceEq, or_true, ↓reduceIte]
    simp_rw [sum_ite_eq_mul_apply]; ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight]
    dsimp only [Matrix.transpose_apply, mgQPMat, Matrix.of_apply]
    simp only [Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte]
    simp_rw [sum_ite_eq_mul_apply]; ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight]
    simp only [Matrix.transpose_apply, mgQPMat, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
      or_false, or_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp only [neg_one_mul, ← Finset.sum_add_distrib, ← neg_add, Finset.sum_neg_distrib]

private lemma isQPFeasible_mgQP_of_bounds {M : MarketSpec} {i : Fin M.nMG}
    {Ps_i Pex_i Rup_i : Fin M.nT → ℝ} {lL_i : ℝ}
    (hlow : IsMGLowerFeasible M i Ps_i Pex_i Rup_i)
    (hbounds : ∀ t : Fin M.nT,
      -lL_i ≤ M.dt * Rup_i t * M.voll i ∧ M.dt * Rup_i t * M.voll i ≤ lL_i) :
    Optimization.IsQPFeasible (mgQPMat M i) (mgQPRHS M i) (mgQPVec Ps_i Pex_i Rup_i lL_i) := by
  rw [isMGLowerFeasible_iff] at hlow; rw [Optimization.isQPFeasible_iff]
  rintro ⟨r, t⟩; rw [mgQPMat_mulVec_apply]
  fin_cases r <;> simp only [mgQPRHS] <;> simp
  · linarith [hlow.1 t]
  · linarith [hlow.1 t]
  · linarith [(hlow.2.1 t).1]
  · linarith [(hlow.2.1 t).2]
  · linarith [(hlow.2.2 t).1]
  · linarith [(hlow.2.2 t).2]
  · linarith [(hbounds t).1]
  · linarith [(hbounds t).2]

/-- When `0 < M.nT`, QP feasibility `Optimization.IsQPFeasible (mgQPMat M i) (mgQPRHS M i)`
coincides with `IsMGLowerFeasible M i Ps_i Pex_i Rup_i ∧ IsM2LinearDRO M i Rup_i lL_i`. -/
theorem isQPFeasible_mgQP_iff (M : MarketSpec) (hnT : 0 < M.nT) (i : Fin M.nMG)
    (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    Optimization.IsQPFeasible (mgQPMat M i) (mgQPRHS M i) (mgQPVec Ps_i Pex_i Rup_i lL_i) ↔
      IsMGLowerFeasible M i Ps_i Pex_i Rup_i ∧ IsM2LinearDRO M i Rup_i lL_i := by
  refine ⟨fun h ↦ ?_, fun ⟨hlow, hdro⟩ ↦
    isQPFeasible_mgQP_of_bounds hlow ((isM2LinearDRO_iff_bounds M i Rup_i lL_i).mp hdro).2⟩
  rw [Optimization.isQPFeasible_iff] at h
  rw [isMGLowerFeasible_iff, isM2LinearDRO_iff_bounds_of_pos M hnT]
  have hrow : ∀ r : Fin 8, ∀ t : Fin M.nT,
      (mgQPMat M i *ᵥ mgQPVec Ps_i Pex_i Rup_i lL_i) (r, t) ≤ mgQPRHS M i (r, t) :=
    fun r t ↦ h (r, t)
  refine ⟨⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · have h0 := hrow 0 t; have h1 := hrow 1 t
    rw [mgQPMat_mulVec_apply] at h0 h1; dsimp only [mgQPRHS] at h0 h1; simp at h0 h1; linarith
  · have h2 := hrow 2 t; rw [mgQPMat_mulVec_apply] at h2; simp [mgQPRHS] at h2; linarith
  · have h3 := hrow 3 t; rw [mgQPMat_mulVec_apply] at h3; simp [mgQPRHS] at h3; linarith
  · have h4 := hrow 4 t; rw [mgQPMat_mulVec_apply] at h4; simp [mgQPRHS] at h4; linarith
  · have h5 := hrow 5 t; rw [mgQPMat_mulVec_apply] at h5; simp [mgQPRHS] at h5; linarith
  · have h6 := hrow 6 t; rw [mgQPMat_mulVec_apply] at h6; simp [mgQPRHS] at h6; linarith
  · have h7 := hrow 7 t; rw [mgQPMat_mulVec_apply] at h7; simp [mgQPRHS] at h7; linarith

/-- Exact equivalence between global primal optimality for microgrid `i`'s linear-DRO lower-level
program and `Optimization.IsQPPrimalOpt` on `(mgQPHessian, mgQPGrad, mgQPMat, mgQPRHS)`. -/
theorem mgLinearDRO_isQP_equiv (M : MarketSpec) (hnT : 0 < M.nT) (i : Fin M.nMG)
    (piR_i piE_i : ℝ) (Ps_i Pex_i Rup_i : Fin M.nT → ℝ) (lL_i : ℝ) :
    Optimization.IsQPPrimalOpt (mgQPHessian M i) (mgQPGrad M i piR_i piE_i) (mgQPMat M i)
        (mgQPRHS M i) (mgQPVec Ps_i Pex_i Rup_i lL_i) ↔
      IsMGLowerFeasible M i Ps_i Pex_i Rup_i ∧ IsM2LinearDRO M i Rup_i lL_i ∧
        ∀ Ps' Pex' Rup' lL', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2LinearDRO M i Rup' lL' →
          mgLinearDROObj M i piR_i piE_i Ps_i Pex_i Rup_i lL_i ≤
            mgLinearDROObj M i piR_i piE_i Ps' Pex' Rup' lL' := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_mgQP_iff M hnT, qpObj_mgQP_eq]
  refine ⟨fun ⟨⟨hlow, hdro⟩, hmin⟩ ↦ ⟨hlow, hdro, fun Ps' Pex' Rup' lL' hlow' hdro' ↦ ?_⟩,
    fun ⟨hlow, hdro, hmin⟩ ↦ ⟨⟨hlow, hdro⟩, fun q hq ↦ ?_⟩⟩
  · have hq := hmin (mgQPVec Ps' Pex' Rup' lL')
      ((isQPFeasible_mgQP_iff M hnT i Ps' Pex' Rup' lL').mpr ⟨hlow', hdro'⟩)
    rwa [qpObj_mgQP_eq] at hq
  · rw [mgQPVec_unpack q] at hq ⊢; rw [qpObj_mgQP_eq]
    have hfeas := (isQPFeasible_mgQP_iff M hnT i _ _ _ _).mp hq
    exact hmin _ _ _ _ hfeas.1 hfeas.2

private noncomputable def linearDROSliceToQPLam (M : MarketSpec) (i : Fin M.nMG)
    (mu : LinearDRODuals M.nMG M.nT) : MGQPCon M.nT → ℝ
  | (r, t) =>
      match r with
      | 0 => max (mu.muPb i t) 0 | 1 => max (-mu.muPb i t) 0
      | 2 => mu.muDnpl i t | 3 => mu.muUppl i t
      | 4 => mu.muDnrl i t | 5 => mu.muUprl i t
      | 6 => mu.muDroPos i t | 7 => mu.muDroNeg i t

private lemma max_sub_neg_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hx.le, max_eq_left (by linarith), zero_sub, neg_neg]

private lemma isQPKKT_mgQP_of_slice (M : MarketSpec) (i : Fin M.nMG)
    (y : MGDecision M.nMG M.nT) (lL : Fin M.nMG → ℝ) (mu : LinearDRODuals M.nMG M.nT)
    (hkkt :
      (∀ t : Fin M.nT,
        2 * M.dt ^ 2 * M.mgCostquad i * y.Ps i t + mu.muPb i t - mu.muDnpl i t + mu.muUppl i t -
          M.gamma * mu.muUprl i t = 0) ∧
      (∀ t : Fin M.nT, M.dt * y.piE i + mu.muPb i t = 0) ∧
      (∀ t : Fin M.nT, M.dt * (M.mgCostRes i - y.piR i) +
          (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) +
          M.dt * M.voll i * (mu.muDroNeg i t - mu.muDroPos i t) -
          mu.muDnrl i t + mu.muUprl i t = 0) ∧
      (M.nu - ∑ t : Fin M.nT, (mu.muDroPos i t + mu.muDroNeg i t) = 0) ∧
      (∀ t : Fin M.nT, y.Pex i t + y.Ps i t = M.mgNetLoad t i) ∧ (0 ≤ lL i) ∧
      (∀ t : Fin M.nT, IsCompPair (lL i + M.dt * y.Rup i t * M.voll i) (mu.muDroPos i t)) ∧
      (∀ t : Fin M.nT, IsCompPair (lL i - M.dt * y.Rup i t * M.voll i) (mu.muDroNeg i t)) ∧
      (∀ t : Fin M.nT, IsCompPair (M.psMax - y.Ps i t) (mu.muUppl i t)) ∧
      (∀ t : Fin M.nT, IsCompPair (M.psMin + y.Ps i t) (mu.muDnpl i t)) ∧
      (∀ t : Fin M.nT, IsCompPair (y.Rup i t) (mu.muDnrl i t)) ∧
      (∀ t : Fin M.nT, IsCompPair (M.gamma * y.Ps i t - y.Rup i t) (mu.muUprl i t))) :
    Optimization.IsQPKKT (mgQPHessian M i) (mgQPGrad M i (y.piR i) (y.piE i)) (mgQPMat M i)
        (mgQPRHS M i) (mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i))
        (linearDROSliceToQPLam M i mu) ∧
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧ IsM2LinearDRO M i (y.Rup i) (lL i) := by
  rcases hkkt with
    ⟨hPs, hPex, hRup, hlL_eq, hpb, hlL_nn, hcPos, hcNeg, hcUppl, hcDnpl, hcDnrl, hcUprl⟩
  have hlow : IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) :=
    (isMGLowerFeasible_iff _ _ _ _ _).mpr ⟨hpb,
      fun t ↦ ⟨by linarith [((isCompPair_iff _ _).mp (hcDnpl t)).1],
        by linarith [((isCompPair_iff _ _).mp (hcUppl t)).1]⟩,
      fun t ↦ ⟨((isCompPair_iff _ _).mp (hcDnrl t)).1,
        by linarith [((isCompPair_iff _ _).mp (hcUprl t)).1]⟩⟩
  have hdro : IsM2LinearDRO M i (y.Rup i) (lL i) := (isM2LinearDRO_iff_bounds _ _ _ _).mpr
    ⟨hlL_nn, fun t ↦ ⟨by linarith [((isCompPair_iff _ _).mp (hcPos t)).1],
      by linarith [((isCompPair_iff _ _).mp (hcNeg t)).1]⟩⟩
  have hqp_feas := isQPFeasible_mgQP_of_bounds hlow ((isM2LinearDRO_iff_bounds M i _ _).mp hdro).2
  have hlam_nn : ∀ k : MGQPCon M.nT, 0 ≤ linearDROSliceToQPLam M i mu k := fun ⟨r, t⟩ ↦ by
    fin_cases r <;> dsimp only [linearDROSliceToQPLam]
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact ((isCompPair_iff _ _).mp (hcDnpl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcUppl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcDnrl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcUprl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcPos t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcNeg t)).2.1
  have hcomp : ∀ k : MGQPCon M.nT, linearDROSliceToQPLam M i mu k *
      ((mgQPMat M i *ᵥ mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i)) k - mgQPRHS M i k) = 0 := by
    rintro ⟨r, t⟩; rw [mgQPMat_mulVec_apply]
    fin_cases r
    · simpa [linearDROSliceToQPLam, mgQPRHS] using Or.inr (by linarith [hpb t])
    · simpa [linearDROSliceToQPLam, mgQPRHS] using Or.inr (by linarith [hpb t])
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcDnpl t)).2.2).symm.imp_right
          fun h ↦ by linarith
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcUppl t)).2.2).symm.imp_right
          fun h ↦ by linarith
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcDnrl t)).2.2).symm
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcUprl t)).2.2).symm.imp_right
          fun h ↦ by linarith
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcPos t)).2.2).symm.imp_right
          fun h ↦ by linarith
    · simpa [linearDROSliceToQPLam, mgQPRHS] using
        (mul_eq_zero.mp ((isCompPair_iff _ _).mp (hcNeg t)).2.2).symm.imp_right
          fun h ↦ by linarith
  have hstat : mgQPGrad M i (y.piR i) (y.piE i) +
      mgQPHessian M i *ᵥ mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i) +
      (mgQPMat M i)ᵀ *ᵥ (linearDROSliceToQPLam M i mu) = 0 := by
    have hhmv := mgQPHessian_mulVec_apply M i (y.Ps i) (y.Pex i) (y.Rup i) (lL i)
    have htmv := mgQPMat_transpose_mulVec_apply M i (linearDROSliceToQPLam M i mu)
    have h0 : ∀ t, (mgQPGrad M i (y.piR i) (y.piE i) +
          mgQPHessian M i *ᵥ mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i) +
          (mgQPMat M i)ᵀ *ᵥ (linearDROSliceToQPLam M i mu)) (Sum.inl (0, t)) = 0 := fun t ↦ by
      dsimp only [Pi.add_apply]; rw [hhmv.1 t, htmv.1 t]
      dsimp only [mgQPGrad, linearDROSliceToQPLam]
      simp only [Fin.isValue, ↓reduceIte]; rw [max_sub_neg_max]; linarith [hPs t]
    have h1 : ∀ t, (mgQPGrad M i (y.piR i) (y.piE i) +
          mgQPHessian M i *ᵥ mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i) +
          (mgQPMat M i)ᵀ *ᵥ (linearDROSliceToQPLam M i mu)) (Sum.inl (1, t)) = 0 := fun t ↦ by
      dsimp only [Pi.add_apply]; rw [hhmv.2.1 t, htmv.2.1 t]
      dsimp only [mgQPGrad, linearDROSliceToQPLam]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [max_sub_neg_max]; linarith [hPex t]
    have h2 : ∀ t, (mgQPGrad M i (y.piR i) (y.piE i) +
          mgQPHessian M i *ᵥ mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i) +
          (mgQPMat M i)ᵀ *ᵥ (linearDROSliceToQPLam M i mu)) (Sum.inl (2, t)) = 0 := fun t ↦ by
      dsimp only [Pi.add_apply]; rw [hhmv.2.2.1 t, htmv.2.2.1 t]
      simp [mgQPGrad, linearDROSliceToQPLam]; linarith [hRup t]
    ext x; rcases x with ⟨c, t⟩ | ⟨⟩
    · fin_cases c; exacts [h0 t, h1 t, h2 t]
    · dsimp only [Pi.add_apply, Pi.zero_apply]
      rw [hhmv.2.2.2, htmv.2.2.2]; simp [mgQPGrad, linearDROSliceToQPLam]; linarith [hlL_eq]
  exact ⟨(Optimization.isQPKKT_iff).mpr ⟨hqp_feas, hlam_nn, hcomp, hstat⟩, hlow, hdro⟩

/-- Sufficiency of `IsMPECLinearDROKKT` for global optimality of every microgrid `i`'s linear-DRO
lower-level program (`0 ≤ M.mgCostquad i`). -/
theorem isLinearDROPrimalOpt_of_isMPECLinearDROKKT (M : MarketSpec)
    (hquad : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) {y : MGDecision M.nMG M.nT}
    {lL : Fin M.nMG → ℝ} {mu : LinearDRODuals M.nMG M.nT}
    (hkkt : IsMPECLinearDROKKT M y lL mu) :
    ∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧ IsM2LinearDRO M i (y.Rup i) (lL i) ∧
        ∀ Ps' Pex' Rup' lL', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2LinearDRO M i Rup' lL' →
          mgLinearDROObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (lL i) ≤
            mgLinearDROObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' lL' := by
  intro i; rw [isMPECLinearDROKKT_def] at hkkt
  obtain ⟨hqpkkt, hlow, hdro⟩ := isQPKKT_mgQP_of_slice M i y lL mu (hkkt i)
  have hopt := Optimization.isQPPrimalOpt_of_isQPKKT (posSemidef_mgQPHessian M i (hquad i)) hqpkkt
  refine ⟨hlow, hdro, fun Ps' Pex' Rup' lL' hlow' hdro' ↦ ?_⟩
  have hle := hopt.le_of_feasible
    (isQPFeasible_mgQP_of_bounds hlow' ((isM2LinearDRO_iff_bounds M i Rup' lL').mp hdro').2)
  rwa [qpObj_mgQP_eq, qpObj_mgQP_eq] at hle

/-- Necessity of `IsMPECLinearDROKKT` for global optimality of every microgrid `i`'s linear-DRO
lower-level program when `0 < M.nT` (via polyhedral QP KKT necessity, requiring no Slater
condition). -/
theorem exists_linearDRODuals_of_isLinearDROPrimalOpt (M : MarketSpec) (hnT : 0 < M.nT)
    {y : MGDecision M.nMG M.nT} {lL : Fin M.nMG → ℝ}
    (hopt : ∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧ IsM2LinearDRO M i (y.Rup i) (lL i) ∧
        ∀ Ps' Pex' Rup' lL', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2LinearDRO M i Rup' lL' →
          mgLinearDROObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (lL i) ≤
            mgLinearDROObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' lL') :
    ∃ mu : LinearDRODuals M.nMG M.nT, IsMPECLinearDROKKT M y lL mu := by
  choose lam hlam using fun i : Fin M.nMG ↦
    Optimization.exists_isQPKKT_of_isQPPrimalOpt (isSymm_mgQPHessian M i)
      ((mgLinearDRO_isQP_equiv M hnT i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i)
          (lL i)).mpr (hopt i))
  let mu : LinearDRODuals M.nMG M.nT :=
    ⟨fun i t ↦ lam i (6, t), fun i t ↦ lam i (7, t), fun i t ↦ lam i (0, t) - lam i (1, t),
      fun i t ↦ lam i (2, t), fun i t ↦ lam i (3, t), fun i t ↦ lam i (4, t),
      fun i t ↦ lam i (5, t)⟩
  refine ⟨mu, ?_⟩
  rw [isMPECLinearDROKKT_def]; intro i
  have hkkt := hlam i
  have hhmv := mgQPHessian_mulVec_apply M i (y.Ps i) (y.Pex i) (y.Rup i) (lL i)
  have htmv := mgQPMat_transpose_mulVec_apply M i (lam i)
  have hstat := hkkt.stationarity
  have hdro := (isM2LinearDRO_iff_bounds M i (y.Rup i) (lL i)).mp (hopt i).2.1
  have hlow := (isMGLowerFeasible_iff M i (y.Ps i) (y.Pex i) (y.Rup i)).mp (hopt i).1
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, hlow.1, hdro.1,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have ht := congr_fun hstat (Sum.inl (0, t)); dsimp only [Pi.add_apply, Pi.zero_apply] at ht
    rw [hhmv.1 t, htmv.1 t] at ht; dsimp only [mgQPGrad] at ht; simp at ht; dsimp [mu]; linarith
  · have ht := congr_fun hstat (Sum.inl (1, t)); dsimp only [Pi.add_apply, Pi.zero_apply] at ht
    rw [hhmv.2.1 t, htmv.2.1 t] at ht; dsimp only [mgQPGrad] at ht; simp at ht; dsimp [mu]; linarith
  · have ht := congr_fun hstat (Sum.inl (2, t)); dsimp only [Pi.add_apply, Pi.zero_apply] at ht
    rw [hhmv.2.2.1 t, htmv.2.2.1 t] at ht; simp [mgQPGrad] at ht; dsimp [mu]; linarith
  · have hu := congr_fun hstat (Sum.inr ()); dsimp only [Pi.add_apply, Pi.zero_apply] at hu
    rw [hhmv.2.2.2, htmv.2.2.2] at hu; dsimp only [mgQPGrad] at hu; dsimp [mu]; linarith
  · have hc := hkkt.comp_slack (6, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    exact (isCompPair_iff _ _).mpr
      ⟨by linarith [(hdro.2 t).1], hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩
  · have hc := hkkt.comp_slack (7, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    exact (isCompPair_iff _ _).mpr
      ⟨by linarith [(hdro.2 t).2], hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩
  · have hc := hkkt.comp_slack (3, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc
    exact (isCompPair_iff _ _).mpr
      ⟨by linarith [(hlow.2.1 t).2], hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩
  · have hc := hkkt.comp_slack (2, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc
    exact (isCompPair_iff _ _).mpr
      ⟨by linarith [(hlow.2.1 t).1], hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩
  · have hc := hkkt.comp_slack (4, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    exact (isCompPair_iff _ _).mpr ⟨(hlow.2.2 t).1, hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩
  · have hc := hkkt.comp_slack (5, t); rw [mgQPMat_mulVec_apply] at hc
    simp only [mgQPRHS, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hc
    exact (isCompPair_iff _ _).mpr
      ⟨by linarith [(hlow.2.2 t).2], hkkt.lam_nonneg _, by dsimp [mu]; linarith⟩

/-- Exact characterization of lower-level linear-DRO primal optimality across all microgrids in
terms of `IsMPECLinearDROKKT` (`0 < M.nT` and `0 ≤ M.mgCostquad i`). -/
theorem isLinearDROPrimalOpt_iff_exists_isMPECLinearDROKKT (M : MarketSpec) (hnT : 0 < M.nT)
    (hquad : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) (y : MGDecision M.nMG M.nT)
    (lL : Fin M.nMG → ℝ) :
    (∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧ IsM2LinearDRO M i (y.Rup i) (lL i) ∧
        ∀ Ps' Pex' Rup' lL', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2LinearDRO M i Rup' lL' →
          mgLinearDROObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (lL i) ≤
            mgLinearDROObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' lL') ↔
      ∃ mu : LinearDRODuals M.nMG M.nT, IsMPECLinearDROKKT M y lL mu :=
  ⟨exists_linearDRODuals_of_isLinearDROPrimalOpt M hnT,
    fun ⟨_, hkkt⟩ ↦ isLinearDROPrimalOpt_of_isMPECLinearDROKKT M hquad hkkt⟩

/-- Parametric bilevel program `Optimization.Bilevel.ParamProgram` modeling microgrid `i`'s
linear-DRO lower-level problem at fixed clearing prices `(piR_i, piE_i)`. -/
@[expose]
noncomputable def mgLinearDROParamProgram (M : MarketSpec) (i : Fin M.nMG) (piR_i piE_i : ℝ) :
    Optimization.Bilevel.ParamProgram Unit (EuclideanSpace ℝ (MGQPVar M.nT))
      (Fin 6 × Fin M.nT) (Fin M.nT) where
  upperSet := Set.univ
  obj y := Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i piR_i piE_i) y.ofLp
  ineqCon j y :=
    match j with
    | (0, t) => -y.ofLp (Sum.inl (0, t)) - M.psMin
    | (1, t) => y.ofLp (Sum.inl (0, t)) - M.psMax
    | (2, t) => -y.ofLp (Sum.inl (2, t))
    | (3, t) => y.ofLp (Sum.inl (2, t)) - M.gamma * y.ofLp (Sum.inl (0, t))
    | (4, t) => -y.ofLp (Sum.inr ()) - M.dt * M.voll i * y.ofLp (Sum.inl (2, t))
    | (5, t) => -y.ofLp (Sum.inr ()) + M.dt * M.voll i * y.ofLp (Sum.inl (2, t))
  eqCon _ t y := y.ofLp (Sum.inl (1, t)) + y.ofLp (Sum.inl (0, t)) - M.mgNetLoad t i

private lemma mgLinearDROParamProgram_convexity (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 ≤ M.mgCostquad i) (piR_i piE_i : ℝ) :
    let P := mgLinearDROParamProgram M i piR_i piE_i
    ConvexOn ℝ Set.univ P.obj ∧ Differentiable ℝ P.obj ∧
      (∀ j, ConvexOn ℝ Set.univ (P.ineqCon j)) ∧ (∀ j, Differentiable ℝ (P.ineqCon j)) ∧
      (∀ x t, ∃ (L : EuclideanSpace ℝ (MGQPVar M.nT) →L[ℝ] ℝ) (c : ℝ),
        P.eqCon x t = fun y ↦ L y + c) := by
  intro P
  let pr := fun x : MGQPVar M.nT ↦ EuclideanSpace.proj (𝕜 := ℝ) x
  have hobj_eq : P.obj = fun y : EuclideanSpace ℝ (MGQPVar M.nT) ↦
      (∑ x : MGQPVar M.nT, mgQPGrad M i piR_i piE_i x * pr x y) + (1 / 2 : ℝ) *
        ∑ x : MGQPVar M.nT, (match x with
          | Sum.inl (c, _) => if c = 0 then 2 * M.mgCostquad i * M.dt ^ 2 else 0
          | Sum.inr () => 0) * (pr x y) ^ 2 := by
    ext y; dsimp [P, mgLinearDROParamProgram, pr]
    rw [Optimization.qpObj_def, dotProduct, dotProduct]
    refine congrArg₂ (· + (1 / 2 : ℝ) * ·) rfl (Finset.sum_congr rfl fun x _ ↦ ?_)
    simp only [mgQPHessian, Matrix.mulVec_diagonal]; change y.ofLp x * _ = _; ring
  have hobj_conv : ConvexOn ℝ Set.univ P.obj := by
    have hqp := Optimization.convexOn_qpObj_of_posSemidef (posSemidef_mgQPHessian M i hquad)
      (mgQPGrad M i piR_i piE_i)
    exact ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      simpa only [P, mgLinearDROParamProgram, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] using
        hqp.2 (mem_univ y₁.ofLp) (mem_univ y₂.ofLp) ha hb hab⟩
  have hobj_diff : Differentiable ℝ P.obj := by
    rw [hobj_eq]
    refine Differentiable.add
      (Differentiable.fun_sum fun x _ ↦ Differentiable.const_mul (pr x).differentiable _)
      (Differentiable.const_mul (Differentiable.fun_sum fun x _ ↦
        Differentiable.const_mul (Differentiable.pow (pr x).differentiable 2) _) _)
  have hineq_aff : ∀ j : Fin 6 × Fin M.nT,
      ∃ (L : EuclideanSpace ℝ (MGQPVar M.nT) →L[ℝ] ℝ) (c : ℝ), P.ineqCon j = fun y ↦ L y + c := by
    rintro ⟨r, t⟩; fin_cases r
    · exact ⟨-(pr (Sum.inl (0, t))), -M.psMin, funext fun y ↦ by
        simp [P, mgLinearDROParamProgram, pr, sub_eq_add_neg]⟩
    · exact ⟨pr (Sum.inl (0, t)), -M.psMax, funext fun y ↦ by
        simp [P, mgLinearDROParamProgram, pr, sub_eq_add_neg]⟩
    · exact ⟨-(pr (Sum.inl (2, t))), 0, funext fun y ↦ by simp [P, mgLinearDROParamProgram, pr]⟩
    · exact ⟨pr (Sum.inl (2, t)) - M.gamma • pr (Sum.inl (0, t)), 0, funext fun y ↦ by
        simp [P, mgLinearDROParamProgram, pr, smul_eq_mul]⟩
    · exact ⟨-(pr (Sum.inr ())) - (M.dt * M.voll i) • pr (Sum.inl (2, t)), 0, funext fun y ↦ by
        simp [P, mgLinearDROParamProgram, pr, smul_eq_mul]⟩
    · exact ⟨-(pr (Sum.inr ())) + (M.dt * M.voll i) • pr (Sum.inl (2, t)), 0, funext fun y ↦ by
        simp [P, mgLinearDROParamProgram, pr, smul_eq_mul]⟩
  have hineq_conv : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j) := fun j ↦ by
    obtain ⟨L, c, hLc⟩ := hineq_aff j; rw [hLc]
    exact ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ by
      have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      simp only [map_add, map_smul, smul_eq_mul]; linarith⟩
  have hineq_diff : ∀ j, Differentiable ℝ (P.ineqCon j) := fun j ↦ by
    obtain ⟨L, c, hLc⟩ := hineq_aff j; rw [hLc]; exact L.differentiable.add_const c
  have heq_aff : ∀ (x : Unit) (t : Fin M.nT),
      ∃ (L : EuclideanSpace ℝ (MGQPVar M.nT) →L[ℝ] ℝ) (c : ℝ), P.eqCon x t = fun y ↦ L y + c :=
    fun _ t ↦ ⟨pr (Sum.inl (1, t)) + pr (Sum.inl (0, t)), -M.mgNetLoad t i, funext fun y ↦ by
      simp [P, mgLinearDROParamProgram, pr, sub_eq_add_neg]⟩
  exact ⟨hobj_conv, hobj_diff, hineq_conv, hineq_diff, heq_aff⟩

/-- All five exact bilevel reformulations (`mpccProj`, `wdpProj`, `mdpProj`, `emdpProj`, `ldrProj`)
of `mgLinearDROParamProgram` coincide with `certifiableSet` when `0 ≤ M.mgCostquad i`. -/
theorem mgLinearDROParamProgram_proj_eq_certifiableSet (M : MarketSpec) (i : Fin M.nMG)
    (hquad : 0 ≤ M.mgCostquad i) (piR_i piE_i : ℝ) :
    let P := mgLinearDROParamProgram M i piR_i piE_i
    P.mpccProj = P.certifiableSet ∧ P.wdpProj = P.certifiableSet ∧
      P.mdpProj = P.certifiableSet ∧ P.emdpProj = P.certifiableSet ∧
      P.ldrProj = P.certifiableSet := by
  intro P
  obtain ⟨hQ_conv, hQ_diff, hG_conv, hG_diff, hH_aff⟩ :=
    mgLinearDROParamProgram_convexity M i hquad piR_i piE_i
  exact ⟨P.mpccProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff,
    P.wdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff,
    P.mdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff,
    P.emdpProj_eq_certifiableSet hQ_conv hQ_diff hG_conv hG_diff hH_aff,
    P.ldrProj_eq_certifiableSet hQ_diff hG_diff hH_aff⟩

/-- Any KKT solution of `IsMPECLinearDROKKT` lifts into `strongDualSet`, `followerResponse`,
`mpccProj`, and all four exact dual reformulations (`wdpProj`, `mdpProj`, `emdpProj`, `ldrProj`)
of `mgLinearDROParamProgram`. -/
theorem isStrongDual_mgLinearDROParamProgram_of_isMPECLinearDROKKT (M : MarketSpec)
    (hquad : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) {y : MGDecision M.nMG M.nT}
    {lL : Fin M.nMG → ℝ} {mu : LinearDRODuals M.nMG M.nT}
    (hkkt : IsMPECLinearDROKKT M y lL mu) (i : Fin M.nMG) :
    let P := mgLinearDROParamProgram M i (y.piR i) (y.piE i)
    let y0 : EuclideanSpace ℝ (MGQPVar M.nT) :=
      WithLp.toLp 2 (mgQPVec (y.Ps i) (y.Pex i) (y.Rup i) (lL i))
    () ∈ P.strongDualSet ∧ y0 ∈ P.followerResponse () ∧ ((), y0) ∈ P.mpccProj ∧
      ((), y0) ∈ P.wdpProj ∧ ((), y0) ∈ P.mdpProj ∧ ((), y0) ∈ P.emdpProj ∧
      ((), y0) ∈ P.ldrProj := by
  intro P y0
  rw [isMPECLinearDROKKT_def] at hkkt
  obtain ⟨hQ_conv, hQ_diff, hG_conv, hG_diff, hH_aff⟩ :=
    mgLinearDROParamProgram_convexity M i (hquad i) (y.piR i) (y.piE i)
  have hslice := hkkt i
  obtain ⟨hqpkkt, _, _⟩ := isQPKKT_mgQP_of_slice M i y lL mu hslice
  rcases hslice with ⟨_, _, _, _, hpb, _, hcPos, hcNeg, hcUppl, hcDnpl, hcDnrl, hcUprl⟩
  let u : Fin 6 × Fin M.nT → ℝ := fun (r, t) ↦
    match r with
    | 0 => mu.muDnpl i t | 1 => mu.muUppl i t | 2 => mu.muDnrl i t
    | 3 => mu.muUprl i t | 4 => mu.muDroPos i t | 5 => mu.muDroNeg i t
  let v : Fin M.nT → ℝ := mu.muPb i
  have hu_nn : ∀ j, 0 ≤ u j := fun ⟨r, t⟩ ↦ by
    fin_cases r <;> dsimp only [u]
    · exact ((isCompPair_iff _ _).mp (hcDnpl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcUppl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcDnrl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcUprl t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcPos t)).2.1
    · exact ((isCompPair_iff _ _).mp (hcNeg t)).2.1
  have hy0_feas : P.IsFollowerFeasible () y0 := by
    rw [Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff]
    refine ⟨fun t ↦ ?_, fun ⟨r, t⟩ ↦ ?_⟩
    · dsimp only [P, mgLinearDROParamProgram, y0]
      simp only [mgQPVec, Fin.isValue, Fin.reduceEq, ↓reduceIte]; linarith [hpb t]
    · fin_cases r <;> dsimp only [P, mgLinearDROParamProgram, y0] <;>
        simp only [mgQPVec, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      · linarith [((isCompPair_iff _ _).mp (hcDnpl t)).1]
      · linarith [((isCompPair_iff _ _).mp (hcUppl t)).1]
      · linarith [((isCompPair_iff _ _).mp (hcDnrl t)).1]
      · linarith [((isCompPair_iff _ _).mp (hcUprl t)).1]
      · linarith [((isCompPair_iff _ _).mp (hcPos t)).1]
      · linarith [((isCompPair_iff _ _).mp (hcNeg t)).1]
  have hcomp : ∀ j, u j * P.ineqCon j y0 = 0 := fun ⟨r, t⟩ ↦ by
    fin_cases r <;> dsimp only [P, mgLinearDROParamProgram, u, y0] <;>
      simp only [mgQPVec, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · linear_combination -((isCompPair_iff _ _).mp (hcDnpl t)).2.2
    · linear_combination -((isCompPair_iff _ _).mp (hcUppl t)).2.2
    · linear_combination -((isCompPair_iff _ _).mp (hcDnrl t)).2.2
    · linear_combination -((isCompPair_iff _ _).mp (hcUprl t)).2.2
    · linear_combination -((isCompPair_iff _ _).mp (hcPos t)).2.2
    · linear_combination -((isCompPair_iff _ _).mp (hcNeg t)).2.2
  have hL_eq_qp : ∀ w : EuclideanSpace ℝ (MGQPVar M.nT),
      P.lagrangian () w u v =
        Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i (y.piR i) (y.piE i)) w.ofLp +
          linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ w.ofLp - mgQPRHS M i) := by
    intro w; have hw_eq := mgQPVec_unpack w.ofLp
    rw [Optimization.Bilevel.ParamProgram.lagrangian_apply]
    have hdot_eq : linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ w.ofLp - mgQPRHS M i) =
        (∑ j, u j * P.ineqCon j w) + (∑ t, v t * P.eqCon () t w) := by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_eight, Fintype.sum_prod_type,
        Fin.sum_univ_six]
      conv_lhs => rw [hw_eq]
      simp_rw [Pi.sub_apply, mgQPMat_mulVec_apply]
      dsimp only [linearDROSliceToQPLam, mgQPRHS, P, mgLinearDROParamProgram, u, v]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hms := max_sub_neg_max (mu.muPb i t)
      linear_combination (w.ofLp (Sum.inl (1, t)) + w.ofLp (Sum.inl (0, t)) - M.mgNetLoad t i) * hms
    have hobj_w : P.obj w =
        Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i (y.piR i) (y.piE i)) w.ofLp := rfl
    linarith [hdot_eq, hobj_w]
  have hL_min : IsMinOn (fun w ↦ P.lagrangian () w u v) Set.univ y0 := fun w _ ↦ by
    change P.lagrangian () y0 u v ≤ P.lagrangian () w u v
    rw [hL_eq_qp w, hL_eq_qp y0]
    have hqsub := Optimization.qpObj_sub_eq (isSymm_mgQPHessian M i)
      (mgQPGrad M i (y.piR i) (y.piE i)) y0.ofLp w.ofLp
    have hstat : mgQPGrad M i (y.piR i) (y.piE i) + mgQPHessian M i *ᵥ y0.ofLp =
        -((mgQPMat M i)ᵀ *ᵥ linearDROSliceToQPLam M i mu) :=
      eq_neg_of_add_eq_zero_left hqpkkt.stationarity
    have htrans : ((mgQPMat M i)ᵀ *ᵥ linearDROSliceToQPLam M i mu) ⬝ᵥ (w.ofLp - y0.ofLp) =
        linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ (w.ofLp - y0.ofLp)) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
    have hquad_nn : 0 ≤ (w.ofLp - y0.ofLp) ⬝ᵥ (mgQPHessian M i *ᵥ (w.ofLp - y0.ofLp)) := by
      simpa using (posSemidef_mgQPHessian M i (hquad i)).dotProduct_mulVec_nonneg (w.ofLp - y0.ofLp)
    have hdot_sub :
        linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ w.ofLp - mgQPRHS M i) -
          linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ y0.ofLp - mgQPRHS M i) =
          linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ (w.ofLp - y0.ofLp)) := by
      rw [← dotProduct_sub, Matrix.mulVec_sub]; congr 1; abel
    have hdiff_id : (Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i (y.piR i) (y.piE i))
          w.ofLp + linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ w.ofLp - mgQPRHS M i)) -
        (Optimization.qpObj (mgQPHessian M i) (mgQPGrad M i (y.piR i) (y.piE i)) y0.ofLp +
          linearDROSliceToQPLam M i mu ⬝ᵥ (mgQPMat M i *ᵥ y0.ofLp - mgQPRHS M i)) =
        (1 / 2 : ℝ) * ((w.ofLp - y0.ofLp) ⬝ᵥ (mgQPHessian M i *ᵥ (w.ofLp - y0.ofLp))) := by
      have hsplit : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by ring
      rw [hsplit, hqsub, hstat, neg_dotProduct, htrans, hdot_sub]; ring
    linarith [hdiff_id, hquad_nn]
  have hloc : IsLocalMin (fun w ↦ P.lagrangian () w u v) y0 :=
    Filter.Eventually.of_forall fun w ↦ hL_min (mem_univ w)
  have hlag_diff := P.lagrangian_differentiable u v hQ_diff hG_diff (hH_aff ()) y0
  have hstat : fderiv ℝ (fun w ↦ P.lagrangian () w u v) y0 = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero hloc hlag_diff.hasFDerivAt
  have hmpcc : ((), y0) ∈ P.mpccProj := ⟨u, v, mem_univ (), hy0_feas, hu_nn, hstat, hcomp⟩
  have hprojs := mgLinearDROParamProgram_proj_eq_certifiableSet M i (hquad i) (y.piR i) (y.piE i)
  have hcert : ((), y0) ∈ P.certifiableSet := hprojs.1 ▸ hmpcc
  exact ⟨hcert.1, hcert.2, hmpcc, hprojs.2.1.symm ▸ hcert, hprojs.2.2.1.symm ▸ hcert,
    hprojs.2.2.2.1.symm ▸ hcert, hprojs.2.2.2.2.symm ▸ hcert⟩

private lemma sum_dro_swap {nT nS : ℕ} (c : ℝ) (sam : Fin nS → Fin nT → ℝ)
    (a : Fin nS → ℝ) (b : Fin nT → ℝ) :
    (∑ s : Fin nS, a s * (c * ∑ t : Fin nT, sam s t * b t)) =
      ∑ t : Fin nT, (c * ∑ s : Fin nS, sam s t * a s) * b t := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma m2Reform_diff_id (M : MarketSpec) (i : Fin M.nMG)
    (y : MGDecision M.nMG M.nT) (d : DROAux M.nMG M.nS) (mu : MPECDuals M.nMG M.nT M.nS)
    (hkkt : IsMPECKKTRepaired M y d mu) (Ps' Pex' Rup' : Fin M.nT → ℝ) (d' : DROAux M.nMG M.nS)
    (hpb' : ∀ t : Fin M.nT, Pex' t + Ps' t = M.mgNetLoad t i) :
    ((∑ t : Fin M.nT, (M.mgCostquad i * (M.dt * Ps' t) ^ 2 + M.dt * M.mgCostRes i * Rup' t +
          M.dt * y.piE i * Pex' t - M.dt * y.piR i * Rup' t)) + M.nu * d'.lL i) -
      ((∑ t : Fin M.nT, (M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          M.dt * y.piE i * y.Pex i t - M.dt * y.piR i * y.Rup i t)) + M.nu * d.lL i) =
      (∑ t : Fin M.nT, M.mgCostquad i * (M.dt * (Ps' t - y.Ps i t)) ^ 2) +
        (∑ t : Fin M.nT, (mu.muDnpl i t * (M.psMin + Ps' t) + mu.muUppl i t * (M.psMax - Ps' t) +
          mu.muDnrl i t * Rup' t + mu.muUprl i t * (M.gamma * Ps' t - Rup' t))) +
        ∑ s : Fin M.nS,
          (mu.muDro3 i s * (M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i + d'.lL i) +
            mu.muDro4 i s *
              (d'.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i)) := by
  rw [isMPECKKTRepaired_def] at hkkt
  rcases hkkt i with
    ⟨hPs, hPex, hRup, hlL_eq, _, heta, hpb, hcsc1, _, hcsc3, hcsc4, hcsc5, hcsc6, hcsc7, hcsc8⟩
  have hmu1 : ∀ s : Fin M.nS, mu.muDro1 i s = 0 := fun s ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      ((isCompPair_iff _ _).mp (hcsc1 s')).2.1).mp heta s (Finset.mem_univ s)
  have hcomp_s_sum0 : ∑ s : Fin M.nS,
      (mu.muDro3 i s * (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i) +
        mu.muDro4 i s *
          (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      linarith [((isCompPair_iff _ _).mp (hcsc3 s)).2.2, ((isCompPair_iff _ _).mp (hcsc4 s)).2.2]
  have hs_comm : ∑ s : Fin M.nS,
      (mu.muDro3 i s * (M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i + d'.lL i) +
        mu.muDro4 i s *
          (d'.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i)) =
      M.nu * (d'.lL i - d.lL i) + ∑ t : Fin M.nT, (M.dt * M.voll i *
        ∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) *
        (y.Rup i t - Rup' t) := by
    have hcomm : ∑ s : Fin M.nS, (mu.muDro3 i s - mu.muDro4 i s) *
          (M.dt * (∑ t : Fin M.nT, M.samples s t * (Rup' t - y.Rup i t)) * M.voll i) =
        ∑ t : Fin M.nT, (M.dt * M.voll i *
            ∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) *
          (y.Rup i t - Rup' t) := by
      have hs : ∀ t, (∑ s : Fin M.nS,
            M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) =
          -(∑ s : Fin M.nS, M.samples s t * (mu.muDro3 i s - mu.muDro4 i s)) := fun t ↦ by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hmu1 s]; ring
      have hswap := sum_dro_swap (M.dt * M.voll i) (fun s t ↦ M.samples s t)
        (fun s ↦ mu.muDro3 i s - mu.muDro4 i s) (fun t ↦ Rup' t - y.Rup i t)
      calc _ = ∑ s : Fin M.nS, (mu.muDro3 i s - mu.muDro4 i s) *
            (M.dt * M.voll i * ∑ t : Fin M.nT, M.samples s t * (Rup' t - y.Rup i t)) :=
          Finset.sum_congr rfl fun s _ ↦ by ring
        _ = _ := by rw [hswap]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hs t]; ring
    have hs_diff : (∑ s : Fin M.nS,
          (mu.muDro3 i s * (M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i + d'.lL i) +
            mu.muDro4 i s *
              (d'.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i))) -
        (∑ s : Fin M.nS,
          (mu.muDro3 i s *
              (M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i + d.lL i) +
            mu.muDro4 i s *
              (d.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * y.Rup i t) * M.voll i))) =
        (∑ s : Fin M.nS, (mu.muDro3 i s + mu.muDro4 i s)) * (d'.lL i - d.lL i) +
          ∑ s : Fin M.nS, (mu.muDro3 i s - mu.muDro4 i s) *
            (M.dt * (∑ t : Fin M.nT, M.samples s t * (Rup' t - y.Rup i t)) * M.voll i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsub_t : (∑ t : Fin M.nT, M.samples s t * Rup' t) -
            (∑ t : Fin M.nT, M.samples s t * y.Rup i t) =
          ∑ t : Fin M.nT, M.samples s t * (Rup' t - y.Rup i t) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      linear_combination (mu.muDro3 i s - mu.muDro4 i s) * M.dt * M.voll i * hsub_t
    have hnu : ∑ s : Fin M.nS, (mu.muDro3 i s + mu.muDro4 i s) = M.nu := by
      rw [Finset.sum_add_distrib]; linarith
    rw [hnu, hcomp_s_sum0, sub_zero, hcomm] at hs_diff; exact hs_diff
  have hpoint_t : ∀ t : Fin M.nT,
      (M.mgCostquad i * (M.dt * Ps' t) ^ 2 + M.dt * M.mgCostRes i * Rup' t +
          M.dt * y.piE i * Pex' t - M.dt * y.piR i * Rup' t) -
        (M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          M.dt * y.piE i * y.Pex i t - M.dt * y.piR i * y.Rup i t) =
        M.mgCostquad i * (M.dt * (Ps' t - y.Ps i t)) ^ 2 +
          (mu.muDnpl i t * (M.psMin + Ps' t) + mu.muUppl i t * (M.psMax - Ps' t) +
            mu.muDnrl i t * Rup' t + mu.muUprl i t * (M.gamma * Ps' t - Rup' t)) +
          (M.dt * M.voll i *
              ∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) *
            (y.Rup i t - Rup' t) := fun t ↦ by
    linear_combination (Ps' t - y.Ps i t) * hPs t + (Pex' t - y.Pex i t) * hPex t +
      (Rup' t - y.Rup i t) * hRup t - mu.muPb i t * (hpb' t - hpb t) -
      ((isCompPair_iff _ _).mp (hcsc5 t)).2.2 - ((isCompPair_iff _ _).mp (hcsc6 t)).2.2 -
      ((isCompPair_iff _ _).mp (hcsc7 t)).2.2 - ((isCompPair_iff _ _).mp (hcsc8 t)).2.2
  have hsum_t : (∑ t : Fin M.nT,
          (M.mgCostquad i * (M.dt * Ps' t) ^ 2 + M.dt * M.mgCostRes i * Rup' t +
            M.dt * y.piE i * Pex' t - M.dt * y.piR i * Rup' t)) -
        (∑ t : Fin M.nT,
          (M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
            M.dt * y.piE i * y.Pex i t - M.dt * y.piR i * y.Rup i t)) =
      (∑ t : Fin M.nT, M.mgCostquad i * (M.dt * (Ps' t - y.Ps i t)) ^ 2) +
        (∑ t : Fin M.nT, (mu.muDnpl i t * (M.psMin + Ps' t) + mu.muUppl i t * (M.psMax - Ps' t) +
          mu.muDnrl i t * Rup' t + mu.muUprl i t * (M.gamma * Ps' t - Rup' t))) +
        ∑ t : Fin M.nT, (M.dt * M.voll i *
            ∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s + mu.muDro4 i s)) *
          (y.Rup i t - Rup' t) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hpoint_t, Finset.sum_add_distrib]
  linarith [hs_comm, hsum_t]

/-- Sufficiency and weak-duality optimality for `IsMPECKKTRepaired`: if `∀ i, 0 ≤ M.mgCostquad i`
and `IsMPECKKTRepaired M y d mu`, then for every microgrid `i`, `(y.Ps i, y.Pex i, y.Rup i, d)` is
feasible for `IsMGLowerFeasible ∧ IsM2ReformAsWritten` and globally minimizes `mgM2ReformObj`
(collapsed to `mgPrimalComponents + M.nu * d.lL i`). -/
theorem isM2ReformPrimalOpt_of_isMPECKKTRepaired (M : MarketSpec)
    (hquad : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) {y : MGDecision M.nMG M.nT}
    {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTRepaired M y d mu) :
    ∀ i : Fin M.nMG,
      IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) ∧
        IsM2ReformAsWritten M i (y.Rup i) d ∧
        ∀ Ps' Pex' Rup' d', IsMGLowerFeasible M i Ps' Pex' Rup' → IsM2ReformAsWritten M i Rup' d' →
          mgM2ReformObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (d.lL i) (d.WL i) ≤
            mgM2ReformObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' (d'.lL i) (d'.WL i) := by
  intro i; have hkkt_orig := hkkt
  rw [isMPECKKTRepaired_def] at hkkt
  rcases hkkt i with
    ⟨_, _, _, _, hW, heta, hpb, hcsc1, hcsc2, hcsc3, hcsc4, hcsc5, hcsc6, hcsc7, hcsc8⟩
  have hmu1 : ∀ s : Fin M.nS, mu.muDro1 i s = 0 := fun s ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      ((isCompPair_iff _ _).mp (hcsc1 s')).2.1).mp heta s (Finset.mem_univ s)
  have hmu2 : ∀ s : Fin M.nS, mu.muDro2 i s = (M.nS : ℝ)⁻¹ := fun s ↦ by
    have hws := hW s; rw [hmu1 s] at hws; linarith
  have hlow : IsMGLowerFeasible M i (y.Ps i) (y.Pex i) (y.Rup i) :=
    (isMGLowerFeasible_iff _ _ _ _ _).mpr ⟨hpb,
      fun t ↦ ⟨by linarith [((isCompPair_iff _ _).mp (hcsc6 t)).1],
        by linarith [((isCompPair_iff _ _).mp (hcsc5 t)).1]⟩,
      fun t ↦ ⟨((isCompPair_iff _ _).mp (hcsc7 t)).1,
        by linarith [((isCompPair_iff _ _).mp (hcsc8 t)).1]⟩⟩
  have href : IsM2ReformAsWritten M i (y.Rup i) d := (isM2ReformAsWritten_def _ _ _ _).mpr
    ⟨fun s ↦ ((isCompPair_iff _ _).mp (hcsc1 s)).1, fun s ↦ ((isCompPair_iff _ _).mp (hcsc2 s)).1,
      fun s ↦ ((isCompPair_iff _ _).mp (hcsc3 s)).1,
      fun s ↦ by linarith [((isCompPair_iff _ _).mp (hcsc4 s)).1]⟩
  refine ⟨hlow, href, fun Ps' Pex' Rup' d' hlow' href' ↦ ?_⟩
  rw [isMGLowerFeasible_iff] at hlow'; rw [isM2ReformAsWritten_def] at href'
  rw [mgM2ReformObj_def, mgM2ReformObj_def, mgPrimalComponents_def, mgPrimalComponents_def]
  have hWL_sum_zero : (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ) = 0 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [← hmu2 s]; exact ((isCompPair_iff _ _).mp (hcsc2 s)).2.2
  have hWL'_nn : 0 ≤ (∑ s : Fin M.nS, d'.WL i s) / (M.nS : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun s _ ↦ href'.2.1 s) (Nat.cast_nonneg _)
  have hquad_ge : 0 ≤ ∑ t : Fin M.nT, M.mgCostquad i * (M.dt * (Ps' t - y.Ps i t)) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hquad i) (sq_nonneg _)
  have hcomp_t_nn : 0 ≤ ∑ t : Fin M.nT,
      (mu.muDnpl i t * (M.psMin + Ps' t) + mu.muUppl i t * (M.psMax - Ps' t) +
        mu.muDnrl i t * Rup' t + mu.muUprl i t * (M.gamma * Ps' t - Rup' t)) :=
    Finset.sum_nonneg fun t _ ↦ add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg ((isCompPair_iff _ _).mp (hcsc6 t)).2.1 (by linarith [(hlow'.2.1 t).1]))
        (mul_nonneg ((isCompPair_iff _ _).mp (hcsc5 t)).2.1 (by linarith [(hlow'.2.1 t).2])))
        (mul_nonneg ((isCompPair_iff _ _).mp (hcsc7 t)).2.1 (hlow'.2.2 t).1))
        (mul_nonneg ((isCompPair_iff _ _).mp (hcsc8 t)).2.1 (by linarith [(hlow'.2.2 t).2]))
  have hcomp_s_nn : 0 ≤ ∑ s : Fin M.nS,
      (mu.muDro3 i s * (M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i + d'.lL i) +
        mu.muDro4 i s * (d'.lL i - M.dt * (∑ t : Fin M.nT, M.samples s t * Rup' t) * M.voll i)) :=
    Finset.sum_nonneg fun s _ ↦ add_nonneg
      (mul_nonneg ((isCompPair_iff _ _).mp (hcsc3 s)).2.1 (href'.2.2.1 s))
      (mul_nonneg ((isCompPair_iff _ _).mp (hcsc4 s)).2.1 (by linarith [href'.2.2.2 s]))
  rw [hWL_sum_zero, add_zero]
  linarith [m2Reform_diff_id M i y d mu hkkt_orig Ps' Pex' Rup' d' hlow'.1]

/-- Weak-duality lower bound for `IsMPECKKTRepaired`: at any feasible point `(Ps', Pex', Rup', d')`
and any KKT triple `(y, d, mu)` with `0 ≤ M.mgCostquad i`, `mgM2ReformObj` at `(y, d)` is at most
`mgM2ReformObj` at `(Ps', Pex', Rup', d')`. -/
theorem isMPECKKTRepaired_implies_weakDuality (M : MarketSpec)
    (hquad : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) {y : MGDecision M.nMG M.nT}
    {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTRepaired M y d mu) (i : Fin M.nMG)
    {Ps' Pex' Rup' : Fin M.nT → ℝ} {d' : DROAux M.nMG M.nS}
    (hlow' : IsMGLowerFeasible M i Ps' Pex' Rup')
    (href' : IsM2ReformAsWritten M i Rup' d') :
    mgM2ReformObj M i (y.piR i) (y.piE i) (y.Ps i) (y.Pex i) (y.Rup i) (d.lL i) (d.WL i) ≤
      mgM2ReformObj M i (y.piR i) (y.piE i) Ps' Pex' Rup' (d'.lL i) (d'.WL i) :=
  (isM2ReformPrimalOpt_of_isMPECKKTRepaired M hquad hkkt i).2.2 Ps' Pex' Rup' d' hlow' href'

end QPEquivalenceAndKKT

/-! ### 4. Big-$M$ complementarity exactness -/

section BigMExactness

/-- Unconditional soundness of the exact Big-$M$ complementarity encoding `bigMExact`: any binary
`u ∈ {0, 1}` satisfying `bigMExact a b bigM u` forces `IsCompPair a b` regardless of `bigM`. -/
theorem isCompPair_of_bigMExact {a b bigM u : ℝ} (h : bigMExact a b bigM u) : IsCompPair a b := by
  rw [bigMExact_iff] at h; rw [isCompPair_iff]
  rcases h with ⟨rfl | rfl, ha, hb, haM, hbM⟩
  · exact ⟨ha, hb, by simp [le_antisymm (by linarith) ha]⟩
  · exact ⟨ha, hb, by simp [le_antisymm (by linarith) hb]⟩

/-- Exact equivalence between `IsCompPair a b` and existence of a binary witness `u` for
`bigMExact a b bigM u` whenever `a ≤ bigM` and `b ≤ bigM`. -/
theorem isCompPair_iff_exists_bigMExact {a b bigM : ℝ} (ha_le : a ≤ bigM) (hb_le : b ≤ bigM) :
    IsCompPair a b ↔ ∃ u : ℝ, bigMExact a b bigM u := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨_, h⟩ ↦ isCompPair_of_bigMExact h⟩
  rw [isCompPair_iff] at hcomp; rcases hcomp with ⟨ha, hb, hab⟩
  rcases eq_or_ne a 0 with ha0 | ha0
  · exact ⟨0, (bigMExact_iff _ _ _ _).mpr
      ⟨Optimization.isBinary_zero, ha, hb, by linarith, by linarith⟩⟩
  · have hb0 : b = 0 := (mul_eq_zero.mp hab).resolve_left ha0
    exact ⟨1, (bigMExact_iff _ _ _ _).mpr
      ⟨Optimization.isBinary_one, ha, hb, by linarith, by linarith⟩⟩

/-- Indexed equivalence between pointwise complementarity `∀ k, IsCompPair (a k) (b k)` and the
existence of a binary indicator family `u : ι → ℝ` satisfying `∀ k, bigMExact (a k) (b k) bigM
(u k)`. -/
theorem forall_isCompPair_iff_exists_bigMExact {ι : Type*} {a b : ι → ℝ} {bigM : ℝ}
    (ha_le : ∀ k, a k ≤ bigM) (hb_le : ∀ k, b k ≤ bigM) :
    (∀ k, IsCompPair (a k) (b k)) ↔ ∃ u : ι → ℝ, ∀ k, bigMExact (a k) (b k) bigM (u k) := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ k ↦ isCompPair_of_bigMExact (hu k)⟩
  choose u hu using fun k ↦ (isCompPair_iff_exists_bigMExact (ha_le k) (hb_le k)).mp (h k)
  exact ⟨u, hu⟩

end BigMExactness

/-! ### 5. Exact objective linearization via strong duality and KKT -/

section ObjectiveLinearization

/-- Per-microgrid procurement linearization identity under `IsMPECLinearDROKKT`. -/
theorem mg_procurement_eq_of_isMPECLinearDROKKT (M : MarketSpec) {y : MGDecision M.nMG M.nT}
    {lL : Fin M.nMG → ℝ} {mu : LinearDRODuals M.nMG M.nT}
    (hkkt : IsMPECLinearDROKKT M y lL mu) (i : Fin M.nMG) :
    ∑ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) =
      (∑ t : Fin M.nT,
        (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax +
          mu.muDnpl i t * M.psMin)) +
        (M.nu * lL i + (M.nS : ℝ)⁻¹ *
          ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M (y.Rup i) (M.samples s)) := by
  rw [isMPECLinearDROKKT_def] at hkkt
  rcases hkkt i with
    ⟨hPs, hPex, hRup, hlL_eq, hpb, _, hcPos, hcNeg, hcUppl, hcDnpl, hcDnrl, hcUprl⟩
  have hpoint : ∀ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) =
      (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
        mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax + mu.muDnpl i t * M.psMin) +
        lL i * (mu.muDroPos i t + mu.muDroNeg i t) +
        (M.nS : ℝ)⁻¹ * M.voll i * (∑ s : Fin M.nS, M.dt * M.samples s t * y.Rup i t) := fun t ↦ by
    have h1 := congrArg (· * y.Ps i t) (hPs t); have h2 := congrArg (· * y.Pex i t) (hPex t)
    have h3 := congrArg (· * y.Rup i t) (hRup t)
    have hpb_mul := congrArg (mu.muPb i t * ·) (hpb t)
    have hsum_s : (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s : Fin M.nS, M.samples s t) * y.Rup i t =
        (M.nS : ℝ)⁻¹ * M.voll i * (∑ s : Fin M.nS, M.dt * M.samples s t * y.Rup i t) := by
      rw [mul_assoc ((M.nS : ℝ)⁻¹ * M.voll i * M.dt) _ (y.Rup i t),
        Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    simp only [zero_mul] at h1 h2 h3
    linarith [((isCompPair_iff _ _).mp (hcPos t)).2.2, ((isCompPair_iff _ _).mp (hcNeg t)).2.2,
      ((isCompPair_iff _ _).mp (hcUppl t)).2.2, ((isCompPair_iff _ _).mp (hcDnpl t)).2.2,
      ((isCompPair_iff _ _).mp (hcDnrl t)).2.2, ((isCompPair_iff _ _).mp (hcUprl t)).2.2]
  simp_rw [hpoint, Finset.sum_add_distrib]
  have hlL_sum : ∑ t : Fin M.nT, lL i * (mu.muDroPos i t + mu.muDroNeg i t) = M.nu * lL i := by
    rw [← Finset.mul_sum]
    have hsum : ∑ t : Fin M.nT, (mu.muDroPos i t + mu.muDroNeg i t) = M.nu := by linarith
    rw [hsum, mul_comm]
  have hdro_sum : (∑ t : Fin M.nT,
        (M.nS : ℝ)⁻¹ * M.voll i * (∑ s : Fin M.nS, M.dt * M.samples s t * y.Rup i t)) =
      (M.nS : ℝ)⁻¹ *
        ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M (y.Rup i) (M.samples s) := by
    simp only [underDeliveredReserve_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hlL_sum, hdro_sum, add_assoc]

/-- Full double-sum ISO procurement linearization identity under `IsMPECLinearDROKKT` and upper-
to-lower coupling `y.piR = x.piR ∧ y.piE = x.piE ∧ y.Rup = x.Rup ∧ y.Pex = x.Pex`. -/
theorem iso_procurement_eq_of_isMPECLinearDROKKT (M : MarketSpec)
    {x : ISODecision M.nK M.nMG M.nT} {y : MGDecision M.nMG M.nT} {lL : Fin M.nMG → ℝ}
    {mu : LinearDRODuals M.nMG M.nT}
    (hpiR : y.piR = x.piR) (hpiE : y.piE = x.piE) (hRup : y.Rup = x.Rup) (hPex : y.Pex = x.Pex)
    (hkkt : IsMPECLinearDROKKT M y lL mu) :
    ∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t) =
      (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
        (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax + mu.muDnpl i t * M.psMin)) +
        ∑ i : Fin M.nMG, (M.nu * lL i + (M.nS : ℝ)⁻¹ *
          ∑ s : Fin M.nS, M.voll i * underDeliveredReserve M (y.Rup i) (M.samples s)) := by
  have hswap :
      (∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t)) =
        ∑ i : Fin M.nMG, ∑ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) := by
    rw [Finset.sum_comm]; simp [hpiR, hpiE, hRup, hPex]
  rw [hswap]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
    mg_procurement_eq_of_isMPECLinearDROKKT M hkkt i
  rw [hsum, Finset.sum_add_distrib]; exact congrArg (· + _) Finset.sum_comm

/-- Exact equivalence between the upper-level ISO objective `isoObjective M x` and the linearized
linear-DRO MPEC objective `mpecLinearDROObjective M x y lL mu` under `IsMPECLinearDROKKT`. -/
theorem isoObjective_eq_mpecLinearDROObjective_of_isMPECLinearDROKKT (M : MarketSpec)
    {x : ISODecision M.nK M.nMG M.nT} {y : MGDecision M.nMG M.nT} {lL : Fin M.nMG → ℝ}
    {mu : LinearDRODuals M.nMG M.nT}
    (hpiR : y.piR = x.piR) (hpiE : y.piE = x.piE) (hRup : y.Rup = x.Rup) (hPex : y.Pex = x.Pex)
    (hkkt : IsMPECLinearDROKKT M y lL mu) :
    isoObjective M x = mpecLinearDROObjective M x y lL mu := by
  rw [isoObjective_def, mpecLinearDROObjective_def,
    iso_procurement_eq_of_isMPECLinearDROKKT M hpiR hpiE hRup hPex hkkt, add_assoc]

/-- Per-microgrid procurement linearization identity under `IsMPECKKTRepaired`. -/
theorem mg_procurement_eq_of_isMPECKKTRepaired (M : MarketSpec) {y : MGDecision M.nMG M.nT}
    {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hkkt : IsMPECKKTRepaired M y d mu) (i : Fin M.nMG) :
    ∑ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) =
      (∑ t : Fin M.nT,
        (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax + mu.muDnpl i t * M.psMin)) +
        (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ)) := by
  rw [isMPECKKTRepaired_def] at hkkt
  rcases hkkt i with
    ⟨hPs, hPex, hRup, hlL_eq, hW, heta, hpb, hcsc1, hcsc2, hcsc3, hcsc4, hcsc5, hcsc6, hcsc7, hcsc8⟩
  have hmu1 : ∀ s : Fin M.nS, mu.muDro1 i s = 0 := fun s ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      ((isCompPair_iff _ _).mp (hcsc1 s')).2.1).mp heta s (Finset.mem_univ s)
  have hWL_sum_zero : (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ) = 0 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_eq_zero fun s _ ↦ by
      have hmu2 : (M.nS : ℝ)⁻¹ = mu.muDro2 i s := by linarith [hW s, hmu1 s]
      rw [hmu2]; exact ((isCompPair_iff _ _).mp (hcsc2 s)).2.2
  have hpoint : ∀ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) =
      (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
        mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax + mu.muDnpl i t * M.psMin) +
        M.dt * M.voll i * (∑ s : Fin M.nS, M.samples s t * (mu.muDro4 i s - mu.muDro3 i s)) *
          y.Rup i t := fun t ↦ by
    have h1 := congrArg (· * y.Ps i t) (hPs t); have h2 := congrArg (· * y.Pex i t) (hPex t)
    have h3 := congrArg (· * y.Rup i t) (hRup t)
    have hpb_mul := congrArg (mu.muPb i t * ·) (hpb t)
    have hdro_eq : (∑ s : Fin M.nS, M.samples s t * (mu.muDro1 i s - mu.muDro3 i s +
          mu.muDro4 i s)) = ∑ s : Fin M.nS, M.samples s t * (mu.muDro4 i s - mu.muDro3 i s) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hmu1 s]; ring
    rw [hdro_eq] at h3; simp only [zero_mul] at h1 h2 h3
    linarith [((isCompPair_iff _ _).mp (hcsc5 t)).2.2, ((isCompPair_iff _ _).mp (hcsc6 t)).2.2,
      ((isCompPair_iff _ _).mp (hcsc7 t)).2.2, ((isCompPair_iff _ _).mp (hcsc8 t)).2.2]
  have hdro_sum : (∑ t : Fin M.nT, M.dt * M.voll i *
        (∑ s : Fin M.nS, M.samples s t * (mu.muDro4 i s - mu.muDro3 i s)) * y.Rup i t) =
      M.nu * d.lL i := by
    have hcomm := (sum_dro_swap (M.dt * M.voll i) (fun s t ↦ M.samples s t)
      (fun s ↦ mu.muDro4 i s - mu.muDro3 i s) (y.Rup i)).symm
    have hs_eq : ∑ s : Fin M.nS, (mu.muDro4 i s - mu.muDro3 i s) *
          (M.dt * M.voll i * ∑ t : Fin M.nT, M.samples s t * y.Rup i t) =
        ∑ s : Fin M.nS, (mu.muDro3 i s + mu.muDro4 i s) * d.lL i :=
      Finset.sum_congr rfl fun s _ ↦ by
        linarith [((isCompPair_iff _ _).mp (hcsc3 s)).2.2, ((isCompPair_iff _ _).mp (hcsc4 s)).2.2]
    rw [hcomm, hs_eq, ← Finset.sum_mul, Finset.sum_add_distrib]
    have hsum : ∑ s : Fin M.nS, mu.muDro3 i s + ∑ s : Fin M.nS, mu.muDro4 i s = M.nu := by linarith
    rw [hsum, mul_comm]
  simp_rw [hpoint, Finset.sum_add_distrib]; rw [hdro_sum, hWL_sum_zero, add_zero]

/-- Full double-sum ISO procurement linearization identity under `IsMPECKKTRepaired` and
upper-to-lower coupling `y.piR = x.piR ∧ y.piE = x.piE ∧ y.Rup = x.Rup ∧ y.Pex = x.Pex`. -/
theorem iso_procurement_eq_of_isMPECKKTRepaired (M : MarketSpec)
    {x : ISODecision M.nK M.nMG M.nT} {y : MGDecision M.nMG M.nT} {d : DROAux M.nMG M.nS}
    {mu : MPECDuals M.nMG M.nT M.nS}
    (hpiR : y.piR = x.piR) (hpiE : y.piE = x.piE) (hRup : y.Rup = x.Rup) (hPex : y.Pex = x.Pex)
    (hkkt : IsMPECKKTRepaired M y d mu) :
    ∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t) =
      (∑ t : Fin M.nT, ∑ i : Fin M.nMG,
        (2 * M.mgCostquad i * (M.dt * y.Ps i t) ^ 2 + M.dt * M.mgCostRes i * y.Rup i t +
          mu.muPb i t * M.mgNetLoad t i + mu.muUppl i t * M.psMax + mu.muDnpl i t * M.psMin)) +
        ∑ i : Fin M.nMG, (M.nu * d.lL i + (∑ s : Fin M.nS, d.WL i s) / (M.nS : ℝ)) := by
  have hswap :
      (∑ t : Fin M.nT, ∑ i : Fin M.nMG, M.dt * (x.piR i * x.Rup i t - x.piE i * x.Pex i t)) =
        ∑ i : Fin M.nMG, ∑ t : Fin M.nT, M.dt * (y.piR i * y.Rup i t - y.piE i * y.Pex i t) := by
    rw [Finset.sum_comm]; simp [hpiR, hpiE, hRup, hPex]
  rw [hswap]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
    mg_procurement_eq_of_isMPECKKTRepaired M hkkt i
  rw [hsum, Finset.sum_add_distrib]
  exact congrArg (· + _) Finset.sum_comm

/-- Exact equivalence between `isoObjective M x` and `mpecObjectiveRepaired M x y d mu` under
`IsMPECKKTRepaired`. -/
theorem isoObjective_eq_mpecObjectiveRepaired_of_isMPECKKTRepaired (M : MarketSpec)
    {x : ISODecision M.nK M.nMG M.nT} {y : MGDecision M.nMG M.nT} {d : DROAux M.nMG M.nS}
    {mu : MPECDuals M.nMG M.nT M.nS}
    (hpiR : y.piR = x.piR) (hpiE : y.piE = x.piE) (hRup : y.Rup = x.Rup) (hPex : y.Pex = x.Pex)
    (hkkt : IsMPECKKTRepaired M y d mu) :
    isoObjective M x = mpecObjectiveRepaired M x y d mu := by
  rw [isoObjective_def, mpecObjectiveRepaired_def,
    iso_procurement_eq_of_isMPECKKTRepaired M hpiR hpiE hRup hPex hkkt, add_assoc]

/-- Exact equivalence between `isoObjective M x` and `mpecObjectiveRepaired M x y d mu` for any
feasible point of `IsMPECFeasibleRepaired`. -/
theorem isoObjective_eq_mpecObjectiveRepaired_of_isMPECFeasibleRepaired (M : MarketSpec)
    {epsInd : Fin M.nMG → ℝ} {x : ISODecision M.nK M.nMG M.nT} {y : MGDecision M.nMG M.nT}
    {c : CVaRAux M.nMG M.nS} {d : DROAux M.nMG M.nS} {mu : MPECDuals M.nMG M.nT M.nS}
    (hfeas : IsMPECFeasibleRepaired M epsInd x y c d mu) :
    isoObjective M x = mpecObjectiveRepaired M x y d mu := by
  rw [isMPECFeasibleRepaired_def] at hfeas
  rcases hfeas with ⟨_, _, hpiR, hpiE, hRup, hPex, hkkt⟩
  exact isoObjective_eq_mpecObjectiveRepaired_of_isMPECKKTRepaired M hpiR hpiE hRup hPex hkkt

end ObjectiveLinearization

end Papers.arxiv_2306_12644
