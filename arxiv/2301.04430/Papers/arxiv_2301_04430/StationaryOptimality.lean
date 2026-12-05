module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2301_04430.FeasibilityGeometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Stationary Optimality, One-Sided Curve Derivatives, and Unique FFW Fixed Point

Constrained wall-clock proxy curve `optWctCurve`, extended-real left and right derivatives of
`optDelayCurve` and `optWctCurve`, strict quasiconvexity of `optWctCurve`, one-sided derivative
characterization of Fluid-Frank-Wolfe (FFW) fixed points (including boundary endpoints and the
single-client single-network-state radial bridge), directional stationarity of `tildeT`, and
existence, uniqueness, deterministic feasibility, and global optimality of `ffwStationaryPoint`
from `arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Constrained wall-clock curve**: `optWctCurve`, `continuousOn_optWctCurve`, `optWctCurve_pos`,
  `isMinOn_prodObj_convFeasibleSet_iff_optWctCurve`,
  `isMinOn_prodObj_feasibleSet_iff_optWctCurve`, `sInf_prodObj_feasibleSet_eq_sInf_optWctCurve`.
- **One-sided derivatives**: `optDelayLeftDeriv`, `optDelayRightDeriv`, `optWctLeftDeriv`,
  `optWctRightDeriv`, `exists_hasDerivWithinAt_Iio_optDelayCurve`,
  `tendsto_optDelayRightDeriv`, `tendsto_optWctRightDeriv`,
  `exists_hasDerivWithinAt_Ioi_optDelayCurve`.
- **Strict quasiconvexity and FFW fixed-point calculus**: `strictQuasiconvexOn_optWctCurve`,
  `isFFWFixedPoint_optDelayCurve_iff`, `isFFWFixedPoint_rMin_iff`, `isFFWFixedPoint_rMax_iff`,
  `isFFWFixedPoint_optDelayCurve_iff_of_hasDerivAt`,
  `isFFWFixedPoint_optDelayCurve_iff_deriv_eq_zero`,
  `strictPseudoconvexStationaryAssump_of_radial_1c1ns`, `existsUnique_isFFWFixedPoint_1c1ns`.
- **Unique FFW stationary point and global optimality**: `optWctCurve_lt_of_stationary_derivs`,
  `claim_tildeT_stationary_of_optWctDeriv`, `existsUnique_optWctDeriv_stationary`,
  `ffwStationaryPoint`, `existsUnique_isFFWFixedPoint`,
  `existsUnique_isFFWFixedPoint_and_isMinOn`.

## Source correspondence

- `prop:unique_stationary` (`main.tex` L1119–1126, L2189–2199): `ffwStationaryPoint`,
  `existsUnique_isFFWFixedPoint`, `existsUnique_isFFWFixedPoint_and_isMinOn`,
  `isMinOn_prodObj_feasibleSet_iff_optWctCurve`, `sInf_prodObj_feasibleSet_eq_sInf_optWctCurve`.
- `prop:1c1ns_1`, `rm:endpoints_fp`, 1C1NS uniqueness (`main.tex` L1736–1789):
  `isFFWFixedPoint_optDelayCurve_iff_of_hasDerivAt`,
  `isFFWFixedPoint_optDelayCurve_iff_deriv_eq_zero`, `isFFWFixedPoint_rMin_iff`,
  `isFFWFixedPoint_rMax_iff`, `strictPseudoconvexStationaryAssump_of_radial_1c1ns`,
  `existsUnique_isFFWFixedPoint_1c1ns`.
- One-sided curve derivatives, `prop:mcmns_quasiconv`, `prop:mcmns_1`,
  `prop:mcmns_t_local_eq_global`, `claim:tL=0` (`main.tex` L2018–2186): `optDelayLeftDeriv`,
  `optDelayRightDeriv`, `optWctLeftDeriv`, `optWctRightDeriv`, `strictQuasiconvexOn_optWctCurve`,
  `isFFWFixedPoint_optDelayCurve_iff`, `claim_tildeT_stationary_of_optWctDeriv`,
  `existsUnique_optWctDeriv_stationary`.

## Formalization notes

`StrictPseudoconvexStationaryAssump` strengthens the literal radial stationary assumption for
multi-dimensional policy boxes, while `strictPseudoconvexStationaryAssump_of_radial_1c1ns` proves
that the literal radial condition suffices in the 1C1NS setting (`README.md#formalization-notes`
§2). Likewise,
`claim_tildeT_stationary_of_optWctDeriv` guards `claim:tL=0` with explicit interiority,
differentiability, and one-sided `HasDerivWithinAt` curve-derivative hypotheses, matching the
boundary and `ℓ_∞` non-smooth counterexamples in `ErrataStationary.lean`
(`README.md#formalization-notes` §6).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Constrained Wall-Clock Proxy Curve `optWctCurve` and Global-Minimizer Equivalence -/

/-- Constrained optimal wall-clock proxy curve `t̂(r) = r * d̄(r)`. -/
def optWctCurve {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : ℝ :=
  r * optDelayCurve q_max N h d_dur μ r

theorem optWctCurve_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctCurve q_max N h d_dur μ r = r * optDelayCurve q_max N h d_dur μ r := by rfl

@[simp, grind =] theorem optWctCurve_apply {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctCurve q_max N h d_dur μ r = r * optDelayCurve q_max N h d_dur μ r := by rfl

/-- `optWctCurve r` coincides with the planar product objective `prodObj` on `(r, d̄(r))`. -/
theorem optWctCurve_eq_prodObj {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctCurve q_max N h d_dur μ r = prodObj (r, optDelayCurve q_max N h d_dur μ r) := by
  simp

section OptWctCurveBasic
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

private lemma optDelayCurve_pos (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    0 < optDelayCurve q_max N h d_dur μ r :=
  (pos_of_mem_convFeasibleSet hass hd hM
    (subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM hr))).2.2.2

/-- Continuity of `optWctCurve` on `[rMin N h, rMax N h q_max]`. -/
theorem continuousOn_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    ContinuousOn (optWctCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) :=
  continuousOn_id.mul (continuousOn_optDelayCurve hass hd hM)

/-- Strict positivity of `optWctCurve` on `[rMin N h, rMax N h q_max]`. -/
theorem optWctCurve_pos (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    0 < optWctCurve q_max N h d_dur μ r :=
  mul_pos (hass.rMin_pos.trans_le hr.1) (optDelayCurve_pos hass hd hM hr)

private lemma optWctCurve_le_prodObj_of_mem_convFeasibleSet
    (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) {x : ℝ × ℝ}
    (hx : x ∈ convFeasibleSet q_max N h d_dur μ) :
    x.1 ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
      optWctCurve q_max N h d_dur μ x.1 ≤ prodObj x := by
  have hp := pos_of_mem_convFeasibleSet hass hd hM hx
  exact ⟨⟨hp.1, hp.2.1⟩, mul_le_mul_of_nonneg_left
    (optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hx) hp.2.2.1.le⟩

/-- Minimizing `prodObj` over `convFeasibleSet` at `(r, optDelayCurve r)` is equivalent to
minimizing `optWctCurve` over `[rMin N h, rMax N h q_max]` at `r`. -/
theorem isMinOn_prodObj_convFeasibleSet_iff_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (_hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    IsMinOn prodObj (convFeasibleSet q_max N h d_dur μ)
        (r, optDelayCurve q_max N h d_dur μ r) ↔
      IsMinOn (optWctCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) r := by
  refine ⟨fun hmin r' hr' ↦ ?_, fun hmin x hx ↦ ?_⟩
  · simpa [optWctCurve_eq_prodObj] using
      hmin (subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM hr'))
  · obtain ⟨hx_Icc, hle⟩ := optWctCurve_le_prodObj_of_mem_convFeasibleSet hass hd hM hx
    exact (optWctCurve_eq_prodObj _ _ _ _ _ r).symm.trans_le ((hmin hx_Icc).trans hle)

/-- Minimizing `prodObj` over `feasibleSet` at `(r, optDelayCurve r)` is equivalent to minimizing
`optWctCurve` over `[rMin N h, rMax N h q_max]` at `r`. -/
theorem isMinOn_prodObj_feasibleSet_iff_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    IsMinOn prodObj (feasibleSet q_max N h d_dur μ)
        (r, optDelayCurve q_max N h d_dur μ r) ↔
      IsMinOn (optWctCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) r := by
  refine ⟨fun hmin r' hr' ↦ ?_, fun hmin x hx ↦ ?_⟩
  · simpa [optWctCurve_eq_prodObj] using hmin (optDelayCurve_mem_feasibleSet hass hd hM hr')
  · exact ((isMinOn_prodObj_convFeasibleSet_iff_optWctCurve hass hd hM hr).mpr hmin)
      (subset_convFeasibleSet _ _ _ _ _ hx)

/-- Equality of global minimum values `inf_{x ∈ feasibleSet} prodObj x` and
`inf_{r ∈ [rMin, rMax]} optWctCurve r`. -/
theorem sInf_prodObj_feasibleSet_eq_sInf_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    sInf (prodObj '' feasibleSet q_max N h d_dur μ) =
      sInf (optWctCurve q_max N h d_dur μ '' Set.Icc (rMin N h) (rMax N h q_max)) := by
  set S₁ := prodObj '' feasibleSet q_max N h d_dur μ
  set S₂ := optWctCurve q_max N h d_dur μ '' Set.Icc (rMin N h) (rMax N h q_max)
  have hI_ne : (Set.Icc (rMin N h) (rMax N h q_max)).Nonempty :=
    Set.nonempty_Icc.mpr hass.rMin_lt_rMax.le
  have hS₁_bdd : BddBelow S₁ :=
    ((isCompact_feasibleSet hass hd μ).image continuous_prodObj).bddBelow
  have hS₂_bdd : BddBelow S₂ :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_optWctCurve hass hd hM)).bddBelow
  refine le_antisymm
    (le_csInf (hI_ne.image _) fun _ ⟨r, hr, hreq⟩ ↦ hreq ▸ csInf_le hS₁_bdd
      ⟨(r, optDelayCurve q_max N h d_dur μ r), optDelayCurve_mem_feasibleSet hass hd hM hr,
        (optWctCurve_eq_prodObj _ _ _ _ _ r).symm⟩)
    (le_csInf ((feasibleSet_nonempty hass.hq_max.le N h d_dur μ).image _)
      fun _ ⟨x, hx, hxeq⟩ ↦ ?_)
  subst hxeq
  obtain ⟨hx_Icc, hle⟩ := optWctCurve_le_prodObj_of_mem_convFeasibleSet hass hd hM
    (subset_convFeasibleSet _ _ _ _ _ hx)
  exact (csInf_le hS₂_bdd ⟨x.1, hx_Icc, rfl⟩).trans hle

end OptWctCurveBasic

/-! ### 2. Extended-Real One-Sided Derivatives of `optDelayCurve` and `optWctCurve` -/

/-- Extended-real left derivative `d̄'_L(r)` of `optDelayCurve`: `⊥` for `r ≤ rMin N h` and the
supremum of left secant slopes over `[rMin N h, r)` otherwise. -/
def optDelayLeftDeriv {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : EReal :=
  if r ≤ rMin N h then ⊥
  else sSup ((fun r' : ℝ ↦
    (((optDelayCurve q_max N h d_dur μ r - optDelayCurve q_max N h d_dur μ r') /
      (r - r') : ℝ) : EReal)) '' Set.Ico (rMin N h) r)

theorem optDelayLeftDeriv_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optDelayLeftDeriv q_max N h d_dur μ r =
      if r ≤ rMin N h then ⊥
      else sSup ((fun r' : ℝ ↦
        (((optDelayCurve q_max N h d_dur μ r - optDelayCurve q_max N h d_dur μ r') /
          (r - r') : ℝ) : EReal)) '' Set.Ico (rMin N h) r) := by rfl

@[simp, grind =] theorem optDelayLeftDeriv_of_le {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {r : ℝ}
    (hr : r ≤ rMin N h) : optDelayLeftDeriv q_max N h d_dur μ r = ⊥ := by
  simp [optDelayLeftDeriv_def, hr]

theorem optDelayLeftDeriv_of_gt {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {r : ℝ}
    (hr : rMin N h < r) :
    optDelayLeftDeriv q_max N h d_dur μ r =
      sSup ((fun r' : ℝ ↦
        (((optDelayCurve q_max N h d_dur μ r - optDelayCurve q_max N h d_dur μ r') /
          (r - r') : ℝ) : EReal)) '' Set.Ico (rMin N h) r) := by
  rw [optDelayLeftDeriv_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hr)]

/-- Extended-real right derivative `d̄'_R(r)` of `optDelayCurve`: `0` for `rMax N h q_max ≤ r` and
the infimum of right secant slopes over `(r, rMax N h q_max]` otherwise. -/
def optDelayRightDeriv {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : EReal :=
  if rMax N h q_max ≤ r then 0
  else sInf ((fun r' : ℝ ↦
    (((optDelayCurve q_max N h d_dur μ r' - optDelayCurve q_max N h d_dur μ r) /
      (r' - r) : ℝ) : EReal)) '' Set.Ioc r (rMax N h q_max))

theorem optDelayRightDeriv_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optDelayRightDeriv q_max N h d_dur μ r =
      if rMax N h q_max ≤ r then 0
      else sInf ((fun r' : ℝ ↦
        (((optDelayCurve q_max N h d_dur μ r' - optDelayCurve q_max N h d_dur μ r) /
          (r' - r) : ℝ) : EReal)) '' Set.Ioc r (rMax N h q_max)) := by rfl

@[simp, grind =] theorem optDelayRightDeriv_of_ge {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {r : ℝ}
    (hr : rMax N h q_max ≤ r) : optDelayRightDeriv q_max N h d_dur μ r = 0 := by
  simp [optDelayRightDeriv_def, hr]

theorem optDelayRightDeriv_of_lt {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {r : ℝ}
    (hr : r < rMax N h q_max) :
    optDelayRightDeriv q_max N h d_dur μ r =
      sInf ((fun r' : ℝ ↦
        (((optDelayCurve q_max N h d_dur μ r' - optDelayCurve q_max N h d_dur μ r) /
          (r' - r) : ℝ) : EReal)) '' Set.Ioc r (rMax N h q_max)) := by
  rw [optDelayRightDeriv_def, ite_eq_right_iff.mpr fun hge ↦ absurd hge (not_le.mpr hr)]

/-- Extended-real left derivative `t̂'_L(r) = d̄(r) + r * d̄'_L(r)` of `optWctCurve`. -/
def optWctLeftDeriv {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : EReal :=
  (optDelayCurve q_max N h d_dur μ r : EReal) +
    (r : EReal) * optDelayLeftDeriv q_max N h d_dur μ r

theorem optWctLeftDeriv_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctLeftDeriv q_max N h d_dur μ r =
      (optDelayCurve q_max N h d_dur μ r : EReal) +
        (r : EReal) * optDelayLeftDeriv q_max N h d_dur μ r := by rfl

@[simp, grind =] theorem optWctLeftDeriv_apply {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctLeftDeriv q_max N h d_dur μ r =
      (optDelayCurve q_max N h d_dur μ r : EReal) +
        (r : EReal) * optDelayLeftDeriv q_max N h d_dur μ r := by rfl

/-- Extended-real right derivative `t̂'_R(r) = d̄(r) + r * d̄'_R(r)` of `optWctCurve`. -/
def optWctRightDeriv {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : EReal :=
  (optDelayCurve q_max N h d_dur μ r : EReal) +
    (r : EReal) * optDelayRightDeriv q_max N h d_dur μ r

theorem optWctRightDeriv_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctRightDeriv q_max N h d_dur μ r =
      (optDelayCurve q_max N h d_dur μ r : EReal) +
        (r : EReal) * optDelayRightDeriv q_max N h d_dur μ r := by rfl

@[simp, grind =] theorem optWctRightDeriv_apply {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ)
    (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optWctRightDeriv q_max N h d_dur μ r =
      (optDelayCurve q_max N h d_dur μ r : EReal) +
        (r : EReal) * optDelayRightDeriv q_max N h d_dur μ r := by rfl

private lemma ereal_sSup_coe_eq {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun x : ℝ ↦ (x : EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
  have hle : sSup ((fun x : ℝ ↦ (x : EReal)) '' S) ≤ ((sSup S : ℝ) : EReal) :=
    sSup_le fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx)
  refine le_antisymm hle ?_
  obtain ⟨x₀, hx₀⟩ := hne
  have hge : (x₀ : EReal) ≤ sSup ((fun x : ℝ ↦ (x : EReal)) '' S) :=
    le_sSup ⟨x₀, hx₀, rfl⟩
  induction hsup : sSup ((fun x : ℝ ↦ (x : EReal)) '' S) using EReal.rec with
  | bot => rw [hsup] at hge; exact absurd hge (not_le_of_gt (EReal.bot_lt_coe x₀))
  | top => exact le_top
  | coe c =>
    exact EReal.coe_le_coe_iff.mpr (csSup_le ⟨x₀, hx₀⟩ fun x hx ↦
      EReal.coe_le_coe_iff.mp (hsup ▸ le_sSup ⟨x, hx, rfl⟩))

private lemma ereal_sInf_coe_eq {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf ((fun x : ℝ ↦ (x : EReal)) '' S) = ((sInf S : ℝ) : EReal) := by
  have hge : ((sInf S : ℝ) : EReal) ≤ sInf ((fun x : ℝ ↦ (x : EReal)) '' S) :=
    le_sInf fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hx)
  refine le_antisymm ?_ hge
  obtain ⟨x₀, hx₀⟩ := hne
  have hle : sInf ((fun x : ℝ ↦ (x : EReal)) '' S) ≤ (x₀ : EReal) :=
    sInf_le ⟨x₀, hx₀, rfl⟩
  induction hinf : sInf ((fun x : ℝ ↦ (x : EReal)) '' S) using EReal.rec with
  | bot => exact bot_le
  | top => rw [hinf] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top x₀))
  | coe c =>
    exact EReal.coe_le_coe_iff.mpr (le_csInf ⟨x₀, hx₀⟩ fun x hx ↦
      EReal.coe_le_coe_iff.mp (hinf ▸ sInf_le ⟨x, hx, rfl⟩))

section OneSidedDerivs
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

/-- On `(rMin N h, rMax N h q_max]`, `optDelayLeftDeriv` is a finite nonpositive real `dL ≤ 0`
realizing `HasDerivWithinAt` on `Set.Iio r` for both `optDelayCurve` and `optWctCurve`. -/
theorem exists_hasDerivWithinAt_Iio_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Ioc (rMin N h) (rMax N h q_max)) :
    ∃ dL : ℝ, dL ≤ 0 ∧
      optDelayLeftDeriv q_max N h d_dur μ r = (dL : EReal) ∧
      optWctLeftDeriv q_max N h d_dur μ r =
        ((optDelayCurve q_max N h d_dur μ r + r * dL : ℝ) : EReal) ∧
      HasDerivWithinAt (optDelayCurve q_max N h d_dur μ) dL (Set.Iio r) r ∧
      HasDerivWithinAt (optWctCurve q_max N h d_dur μ)
        (optDelayCurve q_max N h d_dur μ r + r * dL) (Set.Iio r) r := by
  set a := rMin N h; set b := rMax N h q_max; set f := optDelayCurve q_max N h d_dur μ
  have hr_Icc : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2⟩
  have hconv := convexOn_optDelayCurve hass hd hM
  have hanti := antitoneOn_optDelayCurve hass hd hM
  have hsub_lt : Set.Ico a r = {y ∈ Set.Icc a b | y < r} :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨⟨hy.1, hy.2.le.trans hr.2⟩, hy.2⟩, fun hy ↦ ⟨hy.1.1, hy.2⟩⟩
  have hmono : MonotoneOn (slope f r) (Set.Ico a r) :=
    hsub_lt ▸ hconv.monotoneOn_slope_lt hr_Icc
  have hslope_eq : ∀ r' : ℝ, (f r - f r') / (r - r') = slope f r r' := fun r' ↦ by
    rw [slope_def_field, ← neg_sub r r', ← neg_sub (f r) (f r'), neg_div_neg_eq]
  have hnonpos : ∀ y ∈ slope f r '' Set.Ico a r, y ≤ 0 := by
    rintro _ ⟨r', hr', rfl⟩
    rw [← hslope_eq r']
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hanti ⟨hr'.1, hr'.2.le.trans hr.2⟩ hr_Icc hr'.2.le))
      (sub_pos.mpr hr'.2).le
  have hbdd : BddAbove (slope f r '' Set.Ico a r) := ⟨0, hnonpos⟩
  have hne : (slope f r '' Set.Ico a r).Nonempty := ⟨slope f r a, a, ⟨le_rfl, hr.1⟩, rfl⟩
  set dL : ℝ := sSup (slope f r '' Set.Ico a r)
  have hdL_nonpos : dL ≤ 0 := csSup_le hne hnonpos
  have h_Ioo_sub : Set.Ioo a r ⊆ Set.Ico a r := Set.Ioo_subset_Ico_self
  have h_sSup_eq : sSup (slope f r '' Set.Ioo a r) = dL :=
    hmono.csSup_eq_of_subset_of_forall_exists_le hbdd h_Ioo_sub fun y hy ↦ by
      obtain ⟨z, hyz, hzr⟩ := exists_between hy.2
      exact ⟨z, ⟨hy.1.trans_lt hyz, hzr⟩, hyz.le⟩
  have htend : Tendsto (slope f r) (𝓝[<] r) (𝓝 dL) :=
    h_sSup_eq ▸ (hmono.mono h_Ioo_sub).tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.mpr hr.1)
      (hbdd.mono (Set.image_mono h_Ioo_sub))
  have hderiv_f : HasDerivWithinAt f dL (Set.Iio r) r := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    simpa [Set.mem_Iio] using htend
  have hderiv_t : HasDerivWithinAt (optWctCurve q_max N h d_dur μ) (f r + r * dL)
      (Set.Iio r) r := by
    have hm := ((hasDerivAt_id r).hasDerivWithinAt (s := Set.Iio r)).mul hderiv_f
    rw [id_eq, one_mul] at hm
    exact hm.congr (fun x _ ↦ (optWctCurve_def q_max N h d_dur μ x).symm)
      (optWctCurve_def q_max N h d_dur μ r).symm
  have hL_eq : optDelayLeftDeriv q_max N h d_dur μ r = (dL : EReal) := by
    rw [optDelayLeftDeriv_of_gt hr.1]
    have himg : (fun r' : ℝ ↦ (((f r - f r') / (r - r') : ℝ) : EReal)) '' Set.Ico a r =
        (fun x : ℝ ↦ (x : EReal)) '' (slope f r '' Set.Ico a r) := by
      rw [← Set.image_comp]; exact Set.image_congr fun r' _ ↦ congrArg Real.toEReal (hslope_eq r')
    rw [himg, ereal_sSup_coe_eq hne hbdd]
  refine ⟨dL, hdL_nonpos, hL_eq, ?_, hderiv_f, hderiv_t⟩
  rw [optWctLeftDeriv_apply, hL_eq, ← EReal.coe_mul, ← EReal.coe_add]

private lemma optDelayRightDeriv_nonpos (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) (r : ℝ)
    (hr_lo : rMin N h ≤ r) :
    optDelayRightDeriv q_max N h d_dur μ r ≤ 0 := by
  by_cases hge : rMax N h q_max ≤ r
  · simp [hge]
  · push Not at hge
    rw [optDelayRightDeriv_of_lt hge]
    refine sInf_le_of_le ⟨rMax N h q_max, ⟨hge, le_rfl⟩, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (antitoneOn_optDelayCurve hass hd hM ⟨hr_lo, hge.le⟩
        ⟨hass.rMin_lt_rMax.le, le_rfl⟩ hge.le)) (sub_pos.mpr hge).le

/-- On `[rMin N h, rMax N h q_max)`, the forward difference quotients of `optDelayCurve` tend in
`EReal` to `optDelayRightDeriv` as `δ → 0+`. -/
theorem tendsto_optDelayRightDeriv (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Ico (rMin N h) (rMax N h q_max)) :
    Tendsto (fun δ : ℝ ↦
        (((optDelayCurve q_max N h d_dur μ (r + δ) -
          optDelayCurve q_max N h d_dur μ r) / δ : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (optDelayRightDeriv q_max N h d_dur μ r)) := by
  set a := rMin N h; set b := rMax N h q_max; set f := optDelayCurve q_max N h d_dur μ
  have hr_Icc : r ∈ Set.Icc a b := ⟨hr.1, hr.2.le⟩
  have hbr : 0 < b - r := sub_pos.mpr hr.2
  have hconv := convexOn_optDelayCurve hass hd hM
  let G : ℝ → EReal := fun δ ↦ (((f (r + δ) - f r) / δ : ℝ) : EReal)
  have hG_mono : MonotoneOn G (Set.Ioc 0 (b - r)) := by
    intro δ₁ hδ₁ δ₂ hδ₂ hle
    refine EReal.coe_le_coe_iff.mpr ?_
    have h1 := hconv.monotoneOn_slope_gt hr_Icc
      ⟨⟨hr.1.trans (lt_add_of_pos_right r hδ₁.1).le, by linarith [hδ₁.2]⟩,
        lt_add_of_pos_right r hδ₁.1⟩
      ⟨⟨hr.1.trans (lt_add_of_pos_right r hδ₂.1).le, by linarith [hδ₂.2]⟩,
        lt_add_of_pos_right r hδ₂.1⟩
      (by linarith)
    simpa [slope_def_field] using h1
  have himg_eq : G '' Set.Ioc 0 (b - r) =
      (fun r' : ℝ ↦ (((f r' - f r) / (r' - r) : ℝ) : EReal)) '' Set.Ioc r b := by
    ext z; constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨r + δ, ⟨lt_add_of_pos_right r hδ.1, by linarith [hδ.2]⟩, by simp [G]⟩
    · rintro ⟨r', hr', rfl⟩
      refine ⟨r' - r, ⟨sub_pos.mpr hr'.1, sub_le_sub_right hr'.2 r⟩, ?_⟩
      simp [G]
  rw [optDelayRightDeriv_of_lt hr.2, ← himg_eq, tendsto_order]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hbr] with δ hδ
    exact hx.trans_le (sInf_le ⟨δ, ⟨hδ.1, hδ.2.le⟩, rfl⟩)
  · obtain ⟨_, ⟨δ₀, hδ₀, rfl⟩, hlt⟩ := sInf_lt_iff.mp hx
    filter_upwards [Ioo_mem_nhdsGT hδ₀.1] with δ hδ
    exact (hG_mono ⟨hδ.1, hδ.2.le.trans hδ₀.2⟩ hδ₀ hδ.2.le).trans_lt hlt

/-- On `[rMin N h, rMax N h q_max)`, the forward difference quotients of `optWctCurve` tend in
`EReal` to `optWctRightDeriv` as `δ → 0+`. -/
theorem tendsto_optWctRightDeriv (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Ico (rMin N h) (rMax N h q_max)) :
    Tendsto (fun δ : ℝ ↦
        (((optWctCurve q_max N h d_dur μ (r + δ) -
          optWctCurve q_max N h d_dur μ r) / δ : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (optWctRightDeriv q_max N h d_dur μ r)) := by
  set a := rMin N h; set b := rMax N h q_max; set f := optDelayCurve q_max N h d_dur μ
  have hr_pos : 0 < r := hass.rMin_pos.trans_le hr.1
  have hbr : 0 < b - r := sub_pos.mpr hr.2
  have hquot_eq :
      (fun δ : ℝ ↦ (((optWctCurve q_max N h d_dur μ (r + δ) -
        optWctCurve q_max N h d_dur μ r) / δ : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ ((f (r + δ) + r * ((f (r + δ) - f r) / δ) : ℝ) : EReal)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    congr 1
    rw [optWctCurve_apply, optWctCurve_apply]; field_simp [hδ.ne']; ring
  refine Tendsto.congr' hquot_eq.symm ?_
  have hf_tend : Tendsto (fun δ : ℝ ↦ f (r + δ)) (𝓝[>] 0) (𝓝 (f r)) := by
    have hc : Continuous (fun δ : ℝ ↦ r + δ) := by fun_prop
    have ht0 : Tendsto (fun δ : ℝ ↦ r + δ) (𝓝[>] 0) (𝓝 r) := by
      have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [add_zero] at h1
    have hadd : Tendsto (fun δ : ℝ ↦ r + δ) (𝓝[>] 0) (𝓝[Set.Icc a b] r) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (by filter_upwards [Ioo_mem_nhdsGT hbr] with δ hδ
            exact ⟨hr.1.trans (lt_add_of_pos_right r hδ.1).le, by linarith [hδ.2]⟩)
    exact ((continuousOn_optDelayCurve hass hd hM) r ⟨hr.1, hr.2.le⟩).tendsto.comp hadd
  have hd_tend := tendsto_optDelayRightDeriv hass hd hM hr
  have hd_nonpos := optDelayRightDeriv_nonpos hass hd hM r hr.1
  rw [optWctRightDeriv_apply]
  induction hR : optDelayRightDeriv q_max N h d_dur μ r using EReal.rec with
  | top => rw [hR] at hd_nonpos; exact absurd hd_nonpos (by simp)
  | bot =>
    rw [hR] at hd_tend
    have hbot : (f r : EReal) + (r : EReal) * ⊥ = ⊥ := by
      rw [EReal.coe_mul_bot_of_pos hr_pos]; simp
    rw [hbot, tendsto_order]
    refine ⟨fun x hx ↦ absurd hx not_lt_bot, fun x hx ↦ ?_⟩
    obtain ⟨M_val, hM_lt⟩ : ∃ M_val : ℝ, (M_val : EReal) < x := by
      induction x using EReal.rec with
      | bot => exact absurd hx (lt_irrefl _)
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
      | coe c => exact ⟨c - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hev1 := hd_tend.eventually (gt_mem_nhds (EReal.bot_lt_coe ((M_val - f r) / r)))
    filter_upwards [hev1, Ioo_mem_nhdsGT hbr] with δ hδ_lt hδ_mem
    have hsec_lt : (f (r + δ) - f r) / δ < (M_val - f r) / r := EReal.coe_lt_coe_iff.mp hδ_lt
    have hf_le : f (r + δ) ≤ f r := antitoneOn_optDelayCurve hass hd hM ⟨hr.1, hr.2.le⟩
      ⟨hr.1.trans (lt_add_of_pos_right r hδ_mem.1).le, by linarith [hδ_mem.2]⟩
      (lt_add_of_pos_right r hδ_mem.1).le
    have hsum_lt : f (r + δ) + r * ((f (r + δ) - f r) / δ) < M_val := by
      have hmul : r * ((f (r + δ) - f r) / δ) < M_val - f r := by
        have := mul_lt_mul_of_pos_left hsec_lt hr_pos
        rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
      linarith
    exact (EReal.coe_lt_coe_iff.mpr hsum_lt).trans hM_lt
  | coe dR =>
    rw [hR] at hd_tend
    have hd_real : Tendsto (fun δ : ℝ ↦ (f (r + δ) - f r) / δ) (𝓝[>] 0) (𝓝 dR) :=
      EReal.tendsto_coe.mp hd_tend
    rw [← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.tendsto_coe.mpr (hf_tend.add ((tendsto_const_nhds (x := r)).mul hd_real))

/-- On `(rMin N h, rMax N h q_max)`, `optDelayRightDeriv` is a finite nonpositive real `dR ≤ 0`
satisfying `optDelayLeftDeriv ≤ dR` and realizing `HasDerivWithinAt` on `Set.Ioi r` for both
`optDelayCurve` and `optWctCurve`. -/
theorem exists_hasDerivWithinAt_Ioi_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Ioo (rMin N h) (rMax N h q_max)) :
    ∃ dR : ℝ, dR ≤ 0 ∧
      optDelayLeftDeriv q_max N h d_dur μ r ≤ (dR : EReal) ∧
      optDelayRightDeriv q_max N h d_dur μ r = (dR : EReal) ∧
      optWctRightDeriv q_max N h d_dur μ r =
        ((optDelayCurve q_max N h d_dur μ r + r * dR : ℝ) : EReal) ∧
      HasDerivWithinAt (optDelayCurve q_max N h d_dur μ) dR (Set.Ioi r) r ∧
      HasDerivWithinAt (optWctCurve q_max N h d_dur μ)
        (optDelayCurve q_max N h d_dur μ r + r * dR) (Set.Ioi r) r := by
  set a := rMin N h; set b := rMax N h q_max; set f := optDelayCurve q_max N h d_dur μ
  have hconv := convexOn_optDelayCurve hass hd hM
  have hr_int : r ∈ interior (Set.Icc a b) := by rwa [interior_Icc]
  have hsub_gt : {y ∈ Set.Icc a b | r < y} = Set.Ioc r b :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨hy.2, hy.1.2⟩, fun hy ↦ ⟨⟨(hr.1.trans hy.1).le, hy.2⟩, hy.1⟩⟩
  set dR : ℝ := sInf (slope f r '' Set.Ioc r b)
  have hderiv_f : HasDerivWithinAt f dR (Set.Ioi r) r := by
    have h1 := hconv.hasDerivWithinAt_sInf_slope_of_mem_interior hr_int
    rwa [hsub_gt] at h1
  have hderiv_t : HasDerivWithinAt (optWctCurve q_max N h d_dur μ) (f r + r * dR)
      (Set.Ioi r) r := by
    have hm := ((hasDerivAt_id r).hasDerivWithinAt (s := Set.Ioi r)).mul hderiv_f
    rw [id_eq, one_mul] at hm
    exact hm.congr (fun x _ ↦ (optWctCurve_def q_max N h d_dur μ x).symm)
      (optWctCurve_def q_max N h d_dur μ r).symm
  have hbdd : BddBelow (slope f r '' Set.Ioc r b) :=
    hsub_gt ▸ bddBelow_slope_lt_of_mem_interior hconv hr_int
  have hne : (slope f r '' Set.Ioc r b).Nonempty := ⟨slope f r b, b, ⟨hr.2, le_rfl⟩, rfl⟩
  have hR_eq : optDelayRightDeriv q_max N h d_dur μ r = (dR : EReal) := by
    rw [optDelayRightDeriv_of_lt hr.2]
    have himg : (fun r' : ℝ ↦ (((f r' - f r) / (r' - r) : ℝ) : EReal)) '' Set.Ioc r b =
        (fun x : ℝ ↦ (x : EReal)) '' (slope f r '' Set.Ioc r b) := by
      rw [← Set.image_comp]; exact Set.image_congr fun r' _ ↦ by simp [slope_def_field]
    rw [himg, ereal_sInf_coe_eq hne hbdd]
  have hdR_nonpos : dR ≤ 0 := EReal.coe_le_coe_iff.mp
    (hR_eq ▸ optDelayRightDeriv_nonpos hass hd hM r hr.1.le)
  obtain ⟨dL, _, hL_eq, _, hderiv_L, _⟩ :=
    exists_hasDerivWithinAt_Iio_optDelayCurve hass hd hM ⟨hr.1, hr.2.le⟩
  have hL_le_R : dL ≤ dR := by
    have h1 := hderiv_L.derivWithin (uniqueDiffWithinAt_Iio r)
    have h2 := hderiv_f.derivWithin (uniqueDiffWithinAt_Ioi r)
    rw [← h1, ← h2]
    exact hconv.leftDeriv_le_rightDeriv_of_mem_interior hr_int
  refine ⟨dR, hdR_nonpos, hL_eq ▸ EReal.coe_le_coe_iff.mpr hL_le_R, hR_eq, ?_, hderiv_f, hderiv_t⟩
  rw [optWctRightDeriv_apply, hR_eq, ← EReal.coe_mul, ← EReal.coe_add]

end OneSidedDerivs

/-! ### 3. Strict Quasiconvexity of `optWctCurve` -/

private lemma convex_comb_mem_Ioo {x y u v : ℝ} (hlt : x < y) (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = 1) : u * x + v * y ∈ Set.Ioo x y := by
  refine ⟨?_, ?_⟩
  · calc x = 1 * x := (one_mul x).symm
      _ = (u + v) * x := by rw [huv]
      _ = u * x + v * x := add_mul u v x
      _ < u * x + v * y := add_lt_add_right (mul_lt_mul_of_pos_left hlt hv) (u * x)
  · calc u * x + v * y
        < u * y + v * y := add_lt_add_left (mul_lt_mul_of_pos_left hlt hu) (v * y)
      _ = (u + v) * y := (add_mul u v y).symm
      _ = 1 * y := by rw [huv]
      _ = y := one_mul y

section StrictQuasiconvexOptWct
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

private lemma optWctCurve_lt_max_of_lt (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {r₁ r₂ u v : ℝ} (hr₁ : r₁ ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hr₂ : r₂ ∈ Set.Icc (rMin N h) (rMax N h q_max)) (hlt : r₁ < r₂)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    optWctCurve q_max N h d_dur μ (u • r₁ + v • r₂) <
      max (optWctCurve q_max N h d_dur μ r₁) (optWctCurve q_max N h d_dur μ r₂) := by
  set r_mid := u * r₁ + v * r₂
  have hr_mid_Ioo : r_mid ∈ Set.Ioo r₁ r₂ := convex_comb_mem_Ioo hlt hu hv huv
  obtain ⟨π₁, hπ₁, hR₁, hD₁⟩ := exists_policy_optDelayCurve hass hd hM hr₁
  obtain ⟨π₂, hπ₂, hR₂, hD₂⟩ := exists_policy_optDelayCurve hass hd hM hr₂
  let rv₁ : C → Fin m → ℝ := fun c ↦ vecMap h (π₁ c)
  let rv₂ : C → Fin m → ℝ := fun c ↦ vecMap h (π₂ c)
  have hrv₁ : rv₁ ∈ RPolicyBox C m h q_max := fun c ↦ hass.vecMap_mem_rVecSet (hπ₁ c)
  have hrv₂ : rv₂ ∈ RPolicyBox C m h q_max := fun c ↦ hass.vecMap_mem_rVecSet (hπ₂ c)
  have hrv_ne : rv₁ ≠ rv₂ := fun heq ↦ hlt.ne <| by
    rw [← hR₁, ← hR₂, tildeR_apply, tildeR_apply]
    exact Finset.sum_congr rfl fun c _ ↦ congrArg (fun z ↦ μ c * N z) (congrFun heq c)
  have hT₁ : tildeT N h q_max d_dur μ rv₁ = optWctCurve q_max N h d_dur μ r₁ := by
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hrv₁, ← tildeR_apply, hR₁, optWctCurve_apply, ← hD₁,
      tildeD_apply]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecInv_vecMap (hπ₁ c)]
  have hT₂ : tildeT N h q_max d_dur μ rv₂ = optWctCurve q_max N h d_dur μ r₂ := by
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hrv₂, ← tildeR_apply, hR₂, optWctCurve_apply, ← hD₂,
      tildeD_apply]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecInv_vecMap (hπ₂ c)]
  let φ : ℝ → ℝ := fun δ ↦ ∑ c : C, μ c * N (((1 - δ) • rv₁ + δ • rv₂) c)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul (hass.hN.continuous.comp (by fun_prop))
  have hφ0 : φ 0 = r₁ := by simpa [φ, rv₁, ← tildeR_apply] using hR₁
  have hφ1 : φ 1 = r₂ := by simpa [φ, rv₂, ← tildeR_apply] using hR₂
  obtain ⟨δ, hδ, hφδ⟩ := intermediate_value_Ioo zero_le_one hφ_cont.continuousOn
    ⟨hφ0 ▸ hr_mid_Ioo.1, hφ1 ▸ hr_mid_Ioo.2⟩
  let rvδ : C → Fin m → ℝ := (1 - δ) • rv₁ + δ • rv₂
  have hrvδ : rvδ ∈ RPolicyBox C m h q_max :=
    (convex_rPolicyBox C m h q_max) hrv₁ hrv₂ (sub_pos.mpr hδ.2).le hδ.1.le (sub_add_cancel 1 δ)
  let πδ : C → Fin m → ℝ := fun c ↦ vecInv q_max h (rvδ c)
  have hπδ : IsStationaryPolicy q_max πδ := fun c ↦ hass.vecInv_mem_compVecSet (rvδ c)
  have hRδ : tildeR N h μ πδ = r_mid := (tildeR_vecInv_eq_on_rPolicyBox hass μ hrvδ).trans hφδ
  have ht_le : optWctCurve q_max N h d_dur μ r_mid ≤ tildeT N h q_max d_dur μ rvδ := by
    rw [optWctCurve_apply, tildeT_def, wctProxy_apply, hRδ]
    exact mul_le_mul_of_nonneg_left (hRδ ▸ optDelayCurve_le_tildeD hd hM hπδ)
      (hass.rMin_pos.trans_le (hr₁.1.trans hr_mid_Ioo.1.le)).le
  have hsq := hstat.strictQuasiconvex.2 hrv₁ hrv₂ hrv_ne (sub_pos.mpr hδ.2) hδ.1
    (sub_add_cancel 1 δ)
  rw [hT₁, hT₂] at hsq
  simpa [smul_eq_mul, r_mid] using ht_le.trans_lt hsq

/-- Strict quasiconvexity of `optWctCurve` on `[rMin N h, rMax N h q_max]` under
`StrictPseudoconvexStationaryAssump`. -/
theorem strictQuasiconvexOn_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    StrictQuasiconvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max))
      (optWctCurve q_max N h d_dur μ) := by
  refine ⟨convex_Icc _ _, fun r₁ hr₁ r₂ hr₂ hne u v hu hv huv ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact optWctCurve_lt_max_of_lt hass hd hM hstat hr₁ hr₂ hlt hu hv huv
  · rw [add_comm (u • r₁) (v • r₂), max_comm]
    exact optWctCurve_lt_max_of_lt hass hd hM hstat hr₂ hr₁ hgt hv hu (add_comm v u ▸ huv)

end StrictQuasiconvexOptWct

/-! ### 4. FFW Fixed-Point Derivative Characterization, Endpoint Criteria, and 1C1NS Bridge -/

private lemma ereal_add_mul_nonpos_iff {c r : ℝ} (hr : 0 < r) (y : EReal) :
    (c : EReal) + (r : EReal) * y ≤ 0 ↔ y ≤ ((-c / r : ℝ) : EReal) := by
  induction y using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hr]
  | top => simp [EReal.coe_mul_top_of_pos hr]
  | coe u =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, le_div_iff₀ hr, mul_comm u r]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_mul_nonneg_iff {c r : ℝ} (hr : 0 < r) (y : EReal) :
    0 ≤ (c : EReal) + (r : EReal) * y ↔ ((-c / r : ℝ) : EReal) ≤ y := by
  induction y using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hr]
  | top => simp [EReal.coe_mul_top_of_pos hr]
  | coe u =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, div_le_iff₀ hr, mul_comm u r]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section FFWFixedPointChar
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

/-- Unconditional characterization of FFW fixed points along `optDelayCurve` on
`[rMin N h, rMax N h q_max]` via one-sided derivatives `optWctLeftDeriv ≤ 0` and
`0 ≤ optWctRightDeriv`. -/
theorem isFFWFixedPoint_optDelayCurve_iff (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
        (r, optDelayCurve q_max N h d_dur μ r) ↔
      optWctLeftDeriv q_max N h d_dur μ r ≤ 0 ∧
        0 ≤ optWctRightDeriv q_max N h d_dur μ r := by
  set a := rMin N h; set b := rMax N h q_max; set f := optDelayCurve q_max N h d_dur μ
  have hr_pos : 0 < r := hass.rMin_pos.trans_le hr.1
  have hx_mem : (r, f r) ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM hr)
  have hcurve_iff : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) (r, f r) ↔
      ∀ r' ∈ Set.Icc a b, 0 ≤ f r * (r' - r) + r * (f r' - f r) := by
    rw [isFFWFixedPoint_iff]
    refine ⟨fun ⟨_, hmin⟩ r' hr' ↦ ?_, fun hall ↦ ⟨hx_mem, fun v hv ↦ ?_⟩⟩
    · have hv := hmin (r', f r')
        (subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM hr'))
      simp only [gradProdObj_apply, pairDot_apply] at hv; linarith
    · have hp := pos_of_mem_convFeasibleSet hass hd hM hv
      have hfd := optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hv
      have h1 := hall v.1 ⟨hp.1, hp.2.1⟩
      simp only [gradProdObj_apply, pairDot_apply]
      nlinarith
  have hleft_iff : optWctLeftDeriv q_max N h d_dur μ r ≤ 0 ↔
      ∀ r' ∈ Set.Ico a r, 0 ≤ f r * (r' - r) + r * (f r' - f r) := by
    rw [optWctLeftDeriv_apply, ereal_add_mul_nonpos_iff hr_pos]
    rcases eq_or_lt_of_le hr.1 with hreq | ha_lt
    · rw [← hreq, optDelayLeftDeriv_of_le le_rfl]
      exact ⟨fun _ r' hr' ↦ absurd hr'.1 (not_le_of_gt hr'.2), fun _ ↦ bot_le⟩
    · rw [optDelayLeftDeriv_of_gt ha_lt, sSup_le_iff]
      refine ⟨fun h r' hr' ↦ ?_, fun h _ ⟨r', hr', hzeq⟩ ↦ ?_⟩
      · have hle := EReal.coe_le_coe_iff.mp (h _ ⟨r', hr', rfl⟩)
        have hpos : 0 < r - r' := sub_pos.mpr hr'.2
        rw [div_le_div_iff₀ hpos hr_pos] at hle; nlinarith
      · subst hzeq; refine EReal.coe_le_coe_iff.mpr ?_
        have hpos : 0 < r - r' := sub_pos.mpr hr'.2
        rw [div_le_div_iff₀ hpos hr_pos]; nlinarith [h r' hr']
  have hright_iff : 0 ≤ optWctRightDeriv q_max N h d_dur μ r ↔
      ∀ r' ∈ Set.Ioc r b, 0 ≤ f r * (r' - r) + r * (f r' - f r) := by
    rw [optWctRightDeriv_apply, ereal_add_mul_nonneg_iff hr_pos]
    rcases eq_or_lt_of_le hr.2 with hreq | hb_gt
    · rw [hreq, optDelayRightDeriv_of_ge le_rfl]
      have hfb : 0 < f b := optDelayCurve_pos hass hd hM ⟨hass.rMin_lt_rMax.le, le_rfl⟩
      have hrb : 0 < b := hass.rMax_pos
      have hneg : (-f b / b : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hrb.le
      have hnegE : ((-f b / b : ℝ) : EReal) ≤ 0 := by
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hneg
      exact ⟨fun _ r' hr' ↦ absurd hr'.1 (not_lt_of_ge hr'.2), fun _ ↦ hnegE⟩
    · rw [optDelayRightDeriv_of_lt hb_gt, le_sInf_iff]
      refine ⟨fun h r' hr' ↦ ?_, fun h _ ⟨r', hr', hzeq⟩ ↦ ?_⟩
      · have hle := EReal.coe_le_coe_iff.mp (h _ ⟨r', hr', rfl⟩)
        have hpos : 0 < r' - r := sub_pos.mpr hr'.1
        rw [div_le_div_iff₀ hr_pos hpos] at hle; nlinarith
      · subst hzeq; refine EReal.coe_le_coe_iff.mpr ?_
        have hpos : 0 < r' - r := sub_pos.mpr hr'.1
        rw [div_le_div_iff₀ hr_pos hpos]; nlinarith [h r' hr']
  rw [hcurve_iff, hleft_iff, hright_iff]
  refine ⟨fun hall ↦ ⟨fun r' hr' ↦ hall r' ⟨hr'.1, hr'.2.le.trans hr.2⟩,
      fun r' hr' ↦ hall r' ⟨hr.1.trans hr'.1.le, hr'.2⟩⟩,
    fun ⟨hL, hR⟩ r' hr' ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exact hL r' ⟨hr'.1, hlt⟩
  · simp
  · exact hR r' ⟨hgt, hr'.2⟩

/-- Left-endpoint FFW fixed-point criterion at `rMin N h`: `0 ≤ optWctRightDeriv (rMin N h)`. -/
theorem isFFWFixedPoint_rMin_iff (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
        (rMin N h, optDelayCurve q_max N h d_dur μ (rMin N h)) ↔
      0 ≤ optWctRightDeriv q_max N h d_dur μ (rMin N h) := by
  rw [isFFWFixedPoint_optDelayCurve_iff hass hd hM ⟨le_rfl, hass.rMin_lt_rMax.le⟩]
  have hL : optWctLeftDeriv q_max N h d_dur μ (rMin N h) ≤ 0 := by
    rw [optWctLeftDeriv_apply, optDelayLeftDeriv_of_le le_rfl,
      EReal.coe_mul_bot_of_pos hass.rMin_pos]
    simp
  exact and_iff_right hL

/-- Right-endpoint FFW fixed-point criterion at `rMax N h q_max`:
`optWctLeftDeriv (rMax N h q_max) ≤ 0`. -/
theorem isFFWFixedPoint_rMax_iff (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
        (rMax N h q_max, optDelayCurve q_max N h d_dur μ (rMax N h q_max)) ↔
      optWctLeftDeriv q_max N h d_dur μ (rMax N h q_max) ≤ 0 := by
  rw [isFFWFixedPoint_optDelayCurve_iff hass hd hM ⟨hass.rMin_lt_rMax.le, le_rfl⟩]
  have hR : 0 ≤ optWctRightDeriv q_max N h d_dur μ (rMax N h q_max) := by
    rw [optWctRightDeriv_apply, optDelayRightDeriv_of_ge le_rfl, mul_zero, add_zero,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact (optDelayCurve_pos hass hd hM ⟨hass.rMin_lt_rMax.le, le_rfl⟩).le
  exact and_iff_left hR

/-- At an interior point `r ∈ (rMin N h, rMax N h q_max)` where `optWctCurve` has derivative `t'`,
`(r, optDelayCurve r)` is an FFW fixed point if and only if `t' = 0`. -/
theorem isFFWFixedPoint_optDelayCurve_iff_of_hasDerivAt (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r t' : ℝ}
    (hr : r ∈ Set.Ioo (rMin N h) (rMax N h q_max))
    (hderiv : HasDerivAt (optWctCurve q_max N h d_dur μ) t' r) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
        (r, optDelayCurve q_max N h d_dur μ r) ↔ t' = 0 := by
  obtain ⟨dL, _, _, hWL, _, htL⟩ :=
    exists_hasDerivWithinAt_Iio_optDelayCurve hass hd hM ⟨hr.1, hr.2.le⟩
  obtain ⟨dR, _, _, _, hWR, _, htR⟩ :=
    exists_hasDerivWithinAt_Ioi_optDelayCurve hass hd hM hr
  have heqL : optDelayCurve q_max N h d_dur μ r + r * dL = t' :=
    (htL.derivWithin (uniqueDiffWithinAt_Iio r)).symm.trans
      ((hderiv.hasDerivWithinAt (s := Set.Iio r)).derivWithin (uniqueDiffWithinAt_Iio r))
  have heqR : optDelayCurve q_max N h d_dur μ r + r * dR = t' :=
    (htR.derivWithin (uniqueDiffWithinAt_Ioi r)).symm.trans
      ((hderiv.hasDerivWithinAt (s := Set.Ioi r)).derivWithin (uniqueDiffWithinAt_Ioi r))
  rw [isFFWFixedPoint_optDelayCurve_iff hass hd hM ⟨hr.1.le, hr.2.le⟩, hWL, hWR, heqL, heqR,
    ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ ⟨h0.le, h0.ge⟩⟩

/-- Differentiable interior fixed-point characterization: for `r ∈ (rMin N h, rMax N h q_max)`
with `DifferentiableAt ℝ optWctCurve r`, `(r, optDelayCurve r)` is an FFW fixed point iff
`deriv optWctCurve r = 0`. -/
theorem isFFWFixedPoint_optDelayCurve_iff_deriv_eq_zero (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Ioo (rMin N h) (rMax N h q_max))
    (hdif : DifferentiableAt ℝ (optWctCurve q_max N h d_dur μ) r) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
        (r, optDelayCurve q_max N h d_dur μ r) ↔
      deriv (optWctCurve q_max N h d_dur μ) r = 0 :=
  isFFWFixedPoint_optDelayCurve_iff_of_hasDerivAt hass hd hM hr hdif.hasDerivAt

end FFWFixedPointChar

section OneC1NSRadialBridge

private lemma strictQuasiconvex_and_decrease_1d {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hcrit : ∀ s ∈ Set.Icc a b,
      derivWithin g (Set.Icc a b) s = 0 →
        0 < derivWithin (derivWithin g (Set.Icc a b)) (Set.Icc a b) s) :
    StrictQuasiconvexOn ℝ (Set.Icc a b) g ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≠ y → g y ≤ g x →
        ∃ c > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), g ((1 - τ) * x + τ * y) ≤ g x - c * τ := by
  set I := Set.Icc a b; set g₁ := derivWithin g I; set g₂ := derivWithin g₁ I
  have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hg_diff : DifferentiableOn ℝ g I := hg.differentiableOn (by norm_num)
  have hg₁_C1 : ContDiffOn ℝ 1 g₁ I := hg.derivWithin hUI (by norm_num)
  have hg₁_diff : DifferentiableOn ℝ g₁ I := hg₁_C1.differentiableOn one_ne_zero
  have hg_cont : ContinuousOn g I := hg.continuousOn
  have hg_hdw : ∀ s ∈ I, HasDerivWithinAt g (g₁ s) I s :=
    fun s hs ↦ (hg_diff s hs).hasDerivWithinAt
  have hg₁_hdw : ∀ s ∈ I, HasDerivWithinAt g₁ (g₂ s) I s :=
    fun s hs ↦ (hg₁_diff s hs).hasDerivWithinAt
  have hg_hda : ∀ s ∈ Set.Ioo a b, HasDerivAt g (g₁ s) s := fun s hs ↦
    (hg_hdw s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hno_int_max : ∀ {p q m : ℝ}, a ≤ p → q ≤ b → m ∈ Set.Ioo p q →
      ¬ IsMaxOn g (Set.Icc p q) m := by
    intro p q m hp hq hm hmax
    have hm_Ioo : m ∈ Set.Ioo a b := ⟨hp.trans_lt hm.1, hm.2.trans_le hq⟩
    have hm_I : m ∈ I := ⟨hm_Ioo.1.le, hm_Ioo.2.le⟩
    have hloc : IsLocalMax g m := hmax.isLocalMax (Icc_mem_nhds hm.1 hm.2)
    have hg₁0 : g₁ m = 0 := hloc.hasDerivAt_eq_zero (hg_hda m hm_Ioo)
    have hg₂_pos : 0 < g₂ m := hcrit m hm_I hg₁0
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := I \ {m}) (by simp)).mp
      ((hg₁_hdw m hm_I).mono Set.sdiff_subset)
    have hev : ∀ᶠ z in 𝓝[I \ {m}] m, 0 < slope g₁ m z := hslope.eventually (lt_mem_nhds hg₂_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    set δ := min (ε / 2) ((q - m) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hm.2))
    have hmδ_lt_q : m + δ < q := by
      have := (min_le_right (ε / 2) ((q - m) / 2)).trans_lt (half_lt_self (sub_pos.mpr hm.2))
      linarith
    have hg₁_pos : ∀ z ∈ Set.Ioo m (m + δ), 0 < deriv g z := by
      intro z hz
      have hz_Ioo : z ∈ Set.Ioo a b :=
        ⟨hm_Ioo.1.trans hz.1, (hz.2.trans hmδ_lt_q).trans_le hq⟩
      rw [(hg_hda z hz_Ioo).deriv]
      have hdist : dist z m < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        exact (sub_lt_iff_lt_add'.mpr hz.2).trans ((min_le_left _ _).trans_lt (half_lt_self hε))
      have hsl := hball hdist ⟨⟨hz_Ioo.1.le, hz_Ioo.2.le⟩, hz.1.ne'⟩
      rw [slope_def_field, hg₁0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hz.1)] at hsl
      exact hsl
    have hmono : StrictMonoOn g (Set.Icc m (m + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc m (m + δ))
        (hg_cont.mono fun z hz ↦ ⟨hp.trans (hm.1.le.trans hz.1),
          (hz.2.trans hmδ_lt_q.le).trans hq⟩)
        (by rw [interior_Icc]; exact hg₁_pos)
    have hlt : g m < g (m + δ) :=
      hmono ⟨le_rfl, (lt_add_of_pos_right m hδ_pos).le⟩
        ⟨(lt_add_of_pos_right m hδ_pos).le, le_rfl⟩ (lt_add_of_pos_right m hδ_pos)
    exact not_lt_of_ge (hmax ⟨hm.1.le.trans (lt_add_of_pos_right m hδ_pos).le, hmδ_lt_q.le⟩) hlt
  have hsq_interval : ∀ {p q z : ℝ}, a ≤ p → q ≤ b → z ∈ Set.Ioo p q →
      g z < max (g p) (g q) := by
    intro p q z hp hq hz
    have hpq_sub : Set.Icc p q ⊆ I := fun w hw ↦ ⟨hp.trans hw.1, hw.2.trans hq⟩
    obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz.1.le, hz.2.le⟩
      (hg_cont.mono hpq_sub)
    have hm_end : m = p ∨ m = q := by
      by_contra hne; push Not at hne
      exact hno_int_max hp hq ⟨lt_of_le_of_ne hm_mem.1 hne.1.symm,
        lt_of_le_of_ne hm_mem.2 hne.2⟩ hm_max
    have hgm_le : g m ≤ max (g p) (g q) := by
      rcases hm_end with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
    have hgz_lt : g z < g m := lt_of_le_of_ne (hm_max ⟨hz.1.le, hz.2.le⟩) fun heq ↦
      hno_int_max hp hq hz (fun w hw ↦ heq.symm ▸ hm_max hw)
    exact hgz_lt.trans_le hgm_le
  have hsq : StrictQuasiconvexOn ℝ I g := by
    refine ⟨convex_Icc a b, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    change g (u * x + v * y) < max (g x) (g y)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hsq_interval hx.1 hy.2 (convex_comb_mem_Ioo hlt hu hv huv)
    · rw [add_comm (u * x) (v * y), max_comm]
      exact hsq_interval hy.1 hx.2 (convex_comb_mem_Ioo hgt hv hu (add_comm v u ▸ huv))
  refine ⟨hsq, fun x hx y hy hxy hle ↦ ?_⟩
  have hdir_neg : g₁ x * (y - x) < 0 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hlt_mid : ∀ z ∈ Set.Ioo x y, g z < g x := fun z hz ↦
        (hsq_interval hx.1 hy.2 hz).trans_le (max_eq_left hle).le
      have h_Ioi : HasDerivWithinAt g (g₁ x) (Set.Ioi x) x :=
        ((hg_hdw x hx).mono fun z (hz : z ∈ Set.Ioo x y) ↦ ⟨hx.1.trans hz.1.le,
          hz.2.le.trans hy.2⟩).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hlt)
      have hg₁_le : g₁ x ≤ 0 := by
        refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp h_Ioi) ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt_mid z hz).le)
          (sub_pos.mpr hz.1).le
      have hg₁_ne : g₁ x ≠ 0 := fun h0 ↦ by
        have hg₂_pos : 0 < g₂ x := hcrit x hx h0
        have h₁_Ioi : HasDerivWithinAt g₁ (g₂ x) (Set.Ioi x) x :=
          ((hg₁_hdw x hx).mono fun z (hz : z ∈ Set.Ioo x y) ↦ ⟨hx.1.trans hz.1.le,
            hz.2.le.trans hy.2⟩).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hlt)
        have hev := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp h₁_Ioi).eventually
          (lt_mem_nhds hg₂_pos)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨ε, hε, hball⟩ := hev
        set δ := min (ε / 2) ((y - x) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
        have hxδ_lt_y : x + δ < y := by
          have := (min_le_right (ε / 2) ((y - x) / 2)).trans_lt (half_lt_self (sub_pos.mpr hlt))
          linarith
        have hpos_on : ∀ z ∈ Set.Ioo x (x + δ), 0 < deriv g z := by
          intro z hz
          have hz_Ioo : z ∈ Set.Ioo a b :=
            ⟨hx.1.trans_lt hz.1, (hz.2.trans hxδ_lt_y).trans_le hy.2⟩
          rw [(hg_hda z hz_Ioo).deriv]
          have hdist : dist z x < ε := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
            exact (sub_lt_iff_lt_add'.mpr hz.2).trans
              ((min_le_left _ _).trans_lt (half_lt_self hε))
          have hsl := hball hdist hz.1
          rw [slope_def_field, h0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hz.1)] at hsl
          exact hsl
        have hmono : StrictMonoOn g (Set.Icc x (x + δ)) :=
          strictMonoOn_of_deriv_pos (convex_Icc x (x + δ))
            (hg_cont.mono fun z hz ↦ ⟨hx.1.trans hz.1, (hz.2.trans hxδ_lt_y.le).trans hy.2⟩)
            (by rw [interior_Icc]; exact hpos_on)
        exact absurd (hmono ⟨le_rfl, (lt_add_of_pos_right x hδ_pos).le⟩
          ⟨(lt_add_of_pos_right x hδ_pos).le, le_rfl⟩ (lt_add_of_pos_right x hδ_pos))
          (not_lt.mpr (hlt_mid (x + δ) ⟨lt_add_of_pos_right x hδ_pos, hxδ_lt_y⟩).le)
      exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hg₁_le hg₁_ne) (sub_pos.mpr hlt)
    · have hlt_mid : ∀ z ∈ Set.Ioo y x, g z < g x := fun z hz ↦
        (hsq_interval hy.1 hx.2 hz).trans_le (max_eq_right hle).le
      have h_Iio : HasDerivWithinAt g (g₁ x) (Set.Iio x) x :=
        ((hg_hdw x hx).mono fun z (hz : z ∈ Set.Ioo y x) ↦ ⟨hy.1.trans hz.1.le,
          hz.2.le.trans hx.2⟩).mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT hgt)
      have hg₁_ge : 0 ≤ g₁ x := by
        refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h_Iio) ?_
        filter_upwards [Ioo_mem_nhdsLT hgt] with z hz
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr (hlt_mid z hz).le) (sub_neg.mpr hz.2).le
      have hg₁_ne : g₁ x ≠ 0 := fun h0 ↦ by
        have hg₂_pos : 0 < g₂ x := hcrit x hx h0
        have h₁_Iio : HasDerivWithinAt g₁ (g₂ x) (Set.Iio x) x :=
          ((hg₁_hdw x hx).mono fun z (hz : z ∈ Set.Ioo y x) ↦ ⟨hy.1.trans hz.1.le,
            hz.2.le.trans hx.2⟩).mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT hgt)
        have hev := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h₁_Iio).eventually
          (lt_mem_nhds hg₂_pos)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨ε, hε, hball⟩ := hev
        set δ := min (ε / 2) ((x - y) / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hgt))
        have hy_lt_xδ : y < x - δ := by
          have := (min_le_right (ε / 2) ((x - y) / 2)).trans_lt (half_lt_self (sub_pos.mpr hgt))
          linarith
        have hneg_on : ∀ z ∈ Set.Ioo (x - δ) x, deriv g z < 0 := by
          intro z hz
          have hz_Ioo : z ∈ Set.Ioo a b :=
            ⟨hy.1.trans_lt (hy_lt_xδ.trans hz.1), hz.2.trans_le hx.2⟩
          rw [(hg_hda z hz_Ioo).deriv]
          have hdist : dist z x < ε := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2), neg_sub]
            exact (sub_lt_comm.mp hz.1).trans ((min_le_left _ _).trans_lt (half_lt_self hε))
          have hsl := hball hdist hz.2
          rw [slope_def_field, h0, sub_zero, div_pos_iff] at hsl
          exact (hsl.resolve_left (fun hp ↦ not_lt_of_ge hp.2.le (sub_neg.mpr hz.2))).1
        have hanti : StrictAntiOn g (Set.Icc (x - δ) x) :=
          strictAntiOn_of_deriv_neg (convex_Icc (x - δ) x)
            (hg_cont.mono fun z hz ↦ ⟨hy.1.trans (hy_lt_xδ.le.trans hz.1), hz.2.trans hx.2⟩)
            (by rw [interior_Icc]; exact hneg_on)
        exact absurd (hanti ⟨le_rfl, (sub_lt_self x hδ_pos).le⟩
          ⟨(sub_lt_self x hδ_pos).le, le_rfl⟩ (sub_lt_self x hδ_pos))
          (not_lt.mpr (hlt_mid (x - δ) ⟨hy_lt_xδ, sub_lt_self x hδ_pos⟩).le)
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne hg₁_ge hg₁_ne.symm) (sub_neg.mpr hgt)
  set c := -(g₁ x * (y - x)) / 2
  have hc_pos : 0 < c := half_pos (neg_pos.mpr hdir_neg)
  have h2c : c + c = -(g₁ x * (y - x)) := add_halves _
  have hline_gt : HasDerivWithinAt (fun τ : ℝ ↦ g ((1 - τ) * x + τ * y)) (g₁ x * (y - x))
      (Set.Ioi 0) 0 := by
    have haff : HasDerivWithinAt (fun τ : ℝ ↦ (1 - τ) * x + τ * y) (y - x) (Set.Ioo 0 1) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
      refine (tendsto_const_nhds (x := y - x)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hnum : (1 - τ) * x + τ * y - ((1 - 0) * x + 0 * y) = (y - x) * τ := by ring
      rw [slope_def_field, hnum, sub_zero, mul_div_cancel_right₀ (y - x) hτ.1.ne']
    have hmaps : MapsTo (fun τ : ℝ ↦ (1 - τ) * x + τ * y) (Set.Ioo 0 1) I :=
      fun τ hτ ↦ (convex_Icc a b) hx hy (sub_pos.mpr hτ.2).le hτ.1.le (sub_add_cancel 1 τ)
    have h0_eq : (1 - (0 : ℝ)) * x + (0 : ℝ) * y = x := by ring
    have hg_x : HasDerivWithinAt g (g₁ x) I ((1 - (0 : ℝ)) * x + (0 : ℝ) * y) :=
      h0_eq.symm ▸ hg_hdw x hx
    have hline : HasDerivWithinAt (fun τ : ℝ ↦ g ((1 - τ) * x + τ * y)) (g₁ x * (y - x))
        (Set.Ioo 0 1) 0 :=
      ((hg_x.comp (0 : ℝ) haff hmaps).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
    exact hline.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)
  have hlt_c : g₁ x * (y - x) < -c := by linarith [hc_pos, h2c]
  have hev := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline_gt).eventually
    (gt_mem_nhds hlt_c)
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with τ hτ_sl (hτ_pos : 0 < τ)
  simp only [slope_def_field, sub_zero, one_mul, zero_mul, add_zero] at hτ_sl
  rw [div_lt_iff₀ hτ_pos] at hτ_sl
  linarith

/-- One-client one-network-state (`m = 1`, `[Subsingleton C]`) radial bridge: if `tildeT` is `C²`
on `RPolicyBox C 1 h q_max` and satisfies `RadialUniqueStationaryAssump`, then
`StrictPseudoconvexStationaryAssump` holds automatically. -/
theorem strictPseudoconvexStationaryAssump_of_radial_1c1ns {C : Type*} [Fintype C]
    [Subsingleton C] {q_max : ℝ} {N : (Fin 1 → ℝ) → ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin 1 → ℝ) → C → ℝ} {μ : C → ℝ}
    (hass : ErrorSuffStatAssump 1 q_max N h)
    (hC2 : ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox C 1 h q_max))
    (hrad : RadialUniqueStationaryAssump C 1 q_max N h d_dur μ) :
    StrictPseudoconvexStationaryAssump C 1 q_max N h d_dur μ := by
  by_cases hC : Nonempty C
  · obtain ⟨c₀⟩ := hC
    set a := h 0; set b := h q_max
    set I := Set.Icc a b; set S := RPolicyBox C 1 h q_max; set T := tildeT N h q_max d_dur μ
    have hab : a < b := hass.h_zero_lt_h_q_max
    have hUI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
    have hUS : UniqueDiffOn ℝ S := uniqueDiffOn_rPolicyBox C 1 hab
    let ι : ℝ →L[ℝ] (C → Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let π₀ : (C → Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ Fin 1 → ℝ) c₀)
    have hπ_ι : ∀ s : ℝ, π₀ (ι s) = s := fun _ ↦ rfl
    have hι_π : ∀ x : C → Fin 1 → ℝ, ι (π₀ x) = x := fun x ↦ by
      ext c j; rw [Subsingleton.elim c c₀, Fin.eq_zero j]; rfl
    have hι_mem : ∀ s ∈ I, ι s ∈ S := fun _ hs _ _ ↦ hs
    have hπ_mem : ∀ x ∈ S, π₀ x ∈ I := fun x hx ↦ hx c₀ 0
    let g : ℝ → ℝ := fun s ↦ T (ι s)
    have hT_eq : T = g ∘ π₀ := funext fun x ↦ congrArg T (hι_π x).symm
    have hT_apply : ∀ x : C → Fin 1 → ℝ, tildeT N h q_max d_dur μ x = g (π₀ x) :=
      fun x ↦ congrArg T (hι_π x).symm
    have hg_C2 : ContDiffOn ℝ 2 g I := hC2.comp ι.contDiff.contDiffOn hι_mem
    set g₁ := derivWithin g I
    set g₂ := derivWithin g₁ I
    have hg_diff : DifferentiableOn ℝ g I := hg_C2.differentiableOn (by norm_num)
    have hg₁_diff : DifferentiableOn ℝ g₁ I :=
      (hg_C2.derivWithin hUI (m := 1) (by norm_num)).differentiableOn one_ne_zero
    let L₁ : ℝ →L[ℝ] ((C → Fin 1 → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) π₀
    have hspan_comp : ∀ c : ℝ,
        (ContinuousLinearMap.toSpanSingleton ℝ c).comp π₀ = L₁ c := fun c ↦ by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        L₁, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul]
      ring
    have hfderiv1 : ∀ x ∈ S, fderivWithin ℝ T S x = L₁ (g₁ (π₀ x)) := by
      intro x hx
      have hg_fw : HasFDerivWithinAt g
          (ContinuousLinearMap.toSpanSingleton ℝ (g₁ (π₀ x))) I (π₀ x) :=
        (hg_diff (π₀ x) (hπ_mem x hx)).hasDerivWithinAt.hasFDerivWithinAt
      have hcomp : HasFDerivWithinAt (g ∘ π₀)
          ((ContinuousLinearMap.toSpanSingleton ℝ (g₁ (π₀ x))).comp π₀) S x :=
        hg_fw.comp x π₀.hasFDerivWithinAt hπ_mem
      rw [← hT_eq, hspan_comp] at hcomp
      exact hcomp.fderivWithin (hUS x hx)
    have hfderiv2 : ∀ s ∈ I,
        fderivWithin ℝ (fderivWithin ℝ T S) S (ι s) (ι s) (ι s) = g₂ s * s ^ 2 := by
      intro s hs
      have hxs : ι s ∈ S := hι_mem s hs
      have hg₁_fw : HasFDerivWithinAt g₁
          (ContinuousLinearMap.toSpanSingleton ℝ (g₂ s)) I (π₀ (ι s)) := by
        rw [hπ_ι]; exact (hg₁_diff s hs).hasDerivWithinAt.hasFDerivWithinAt
      have hcomp1 : HasFDerivWithinAt (g₁ ∘ π₀)
          ((ContinuousLinearMap.toSpanSingleton ℝ (g₂ s)).comp π₀) S (ι s) :=
        hg₁_fw.comp (ι s) π₀.hasFDerivWithinAt hπ_mem
      have hcomp2 : HasFDerivWithinAt (fun x ↦ L₁ (g₁ (π₀ x)))
          (L₁.comp ((ContinuousLinearMap.toSpanSingleton ℝ (g₂ s)).comp π₀)) S (ι s) :=
        L₁.hasFDerivAt.comp_hasFDerivWithinAt (ι s) hcomp1
      have hcongr := hcomp2.congr (fun x hx ↦ hfderiv1 x hx) (hfderiv1 (ι s) hxs)
      rw [hcongr.fderivWithin (hUS (ι s) hxs)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        L₁, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul, hπ_ι]
      ring
    have hcrit : ∀ s ∈ I, g₁ s = 0 → 0 < g₂ s := by
      intro s hs hg10
      have h1 : fderivWithin ℝ T S (ι s) (ι s) = 0 := by
        rw [hfderiv1 (ι s) (hι_mem s hs), hπ_ι, hg10, map_zero, zero_apply]
      have h2 := hrad (ι s) (hι_mem s hs) h1
      rw [hfderiv2 s hs] at h2
      exact pos_of_mul_pos_left h2 (sq_nonneg s)
    obtain ⟨hsq_g, hdec_g⟩ := strictQuasiconvex_and_decrease_1d hab hg_C2 hcrit
    refine ⟨⟨convex_rPolicyBox C 1 h q_max, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩,
      fun x hx y hy hxy hle ↦ ?_⟩
    · have hne_π : π₀ x ≠ π₀ y := fun heq ↦ hxy (by rw [← hι_π x, ← hι_π y, heq])
      have hlt := hsq_g.2 (hπ_mem x hx) (hπ_mem y hy) hne_π hu hv huv
      rw [hT_apply, hT_apply, hT_apply, map_add, map_smul, map_smul]
      exact hlt
    · have hne_π : π₀ x ≠ π₀ y := fun heq ↦ hxy (by rw [← hι_π x, ← hι_π y, heq])
      have hle_g : g (π₀ y) ≤ g (π₀ x) := by rw [← hT_apply, ← hT_apply]; exact hle
      obtain ⟨c, hc, hev⟩ := hdec_g (π₀ x) (hπ_mem x hx) (π₀ y) (hπ_mem y hy) hne_π hle_g
      refine ⟨c, hc, hev.mono fun τ hτ ↦ ?_⟩
      rw [hT_apply, hT_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact hτ
  · have : IsEmpty C := not_nonempty_iff.mp hC
    have hsub : ∀ x y : C → Fin 1 → ℝ, x = y := fun x y ↦ funext fun c ↦ IsEmpty.elim this c
    exact ⟨⟨convex_rPolicyBox C 1 h q_max, fun x _ y _ hxy ↦ absurd (hsub x y) hxy⟩,
      fun x _ y _ hxy ↦ absurd (hsub x y) hxy⟩

end OneC1NSRadialBridge

/-! ### 5. Directional Stationarity of `tildeT`, Unique FFW Fixed Point, and Global Optimality -/

section UniqueStationaryAndGlobalMin
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

/-- Under `StrictPseudoconvexStationaryAssump`, any `r ∈ [rMin N h, rMax N h q_max]` satisfying
`optWctLeftDeriv r ≤ 0` and `0 ≤ optWctRightDeriv r` is the strict global minimizer of
`optWctCurve` on `[rMin N h, rMax N h q_max]`. -/
theorem optWctCurve_lt_of_stationary_derivs (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {r r' : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hL : optWctLeftDeriv q_max N h d_dur μ r ≤ 0)
    (hR : 0 ≤ optWctRightDeriv q_max N h d_dur μ r)
    (hr' : r' ∈ Set.Icc (rMin N h) (rMax N h q_max)) (hne : r' ≠ r) :
    optWctCurve q_max N h d_dur μ r < optWctCurve q_max N h d_dur μ r' := by
  by_contra! hle
  set f := optDelayCurve q_max N h d_dur μ
  have hfp : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) (r, f r) :=
    (isFFWFixedPoint_optDelayCurve_iff hass hd hM hr).mpr ⟨hL, hR⟩
  obtain ⟨π, hπ, hRr, hDr⟩ := exists_policy_optDelayCurve hass hd hM hr
  obtain ⟨π', hπ', hRr', hDr'⟩ := exists_policy_optDelayCurve hass hd hM hr'
  let x : C → Fin m → ℝ := fun k ↦ vecMap h (π k)
  let y : C → Fin m → ℝ := fun k ↦ vecMap h (π' k)
  have hx : x ∈ RPolicyBox C m h q_max := fun k ↦ hass.vecMap_mem_rVecSet (hπ k)
  have hy : y ∈ RPolicyBox C m h q_max := fun k ↦ hass.vecMap_mem_rVecSet (hπ' k)
  have hxy : x ≠ y := fun heq ↦ hne.symm <| by
    rw [← hRr, ← hRr', tildeR_apply, tildeR_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun z ↦ μ k * N z) (congrFun heq k)
  have hTx : tildeT N h q_max d_dur μ x = optWctCurve q_max N h d_dur μ r := by
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hx, ← tildeR_apply, hRr, optWctCurve_apply, ← hDr,
      tildeD_apply]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hass.vecInv_vecMap (hπ k)]
  have hTy : tildeT N h q_max d_dur μ y = optWctCurve q_max N h d_dur μ r' := by
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hy, ← tildeR_apply, hRr', optWctCurve_apply, ← hDr',
      tildeD_apply]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hass.vecInv_vecMap (hπ' k)]
  obtain ⟨c, hc_pos, hev_dec⟩ :=
    hstat.firstOrderDecrease x hx y hy hxy (by rwa [hTx, hTy])
  let z : ℝ → C → Fin m → ℝ := fun s ↦ (1 - s) • x + s • y
  let D : ℝ → ℝ := fun s ↦ ∑ k : C, μ k * d_dur (vecInv q_max h (z s k)) k
  have hD_cont : Continuous D :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul <|
      (hd.cont k).comp_continuous (hass.continuous_vecInv.comp (by dsimp [z]; fun_prop))
        fun s ↦ hass.vecInv_mem_compVecSet (z s k)
  have hD0 : D 0 = f r := by
    dsimp [D, z]; simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hass.vecInv_vecMap (hπ k)]).trans hDr
  set L_ρ : ℝ := ∑ k : C, μ k * N (y k - x k)
  have htend_err : Tendsto (fun s : ℝ ↦ L_ρ * |D s - f r|) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ ↦ L_ρ * |D s - f r|) (𝓝 0) (𝓝 (L_ρ * |D 0 - f r|)) :=
      (tendsto_const_nhds (x := L_ρ)).mul
        (((hD_cont.tendsto 0).sub (tendsto_const_nhds (x := f r))).abs)
    rwa [hD0, sub_self, abs_zero, mul_zero] at ht
  have hev_small : ∀ᶠ s in 𝓝[>] (0 : ℝ), L_ρ * |D s - f r| < c / 2 :=
    (htend_err.eventually (gt_mem_nhds (half_pos hc_pos))).filter_mono nhdsWithin_le_nhds
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, ⟨⟨hs_dec, hs_Ioo⟩, hs_err⟩⟩ :=
    ((hev_dec.and (Ioo_mem_nhdsGT zero_lt_one)).and hev_small).exists
  have hzs : z s ∈ RPolicyBox C m h q_max :=
    (convex_rPolicyBox C m h q_max) hx hy (sub_pos.mpr hs_Ioo.2).le hs_Ioo.1.le
      (sub_add_cancel 1 s)
  let πs : C → Fin m → ℝ := fun k ↦ vecInv q_max h (z s k)
  have hπs : IsStationaryPolicy q_max πs := fun k ↦ hass.vecInv_mem_compVecSet (z s k)
  set ρs := tildeR N h μ πs
  have hvs_mem : (ρs, D s) ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨πs, hπs, rfl⟩
  have hfw : 0 ≤ pairDot (gradProdObj (r, f r)) ((ρs, D s) - (r, f r)) := by
    rw [pairDot_sub_right]; linarith [hfp.2 (ρs, D s) hvs_mem]
  have hTzs : tildeT N h q_max d_dur μ (z s) = prodObj (ρs, D s) := rfl
  have hprod_id : prodObj (ρs, D s) =
      prodObj (r, f r) + pairDot (gradProdObj (r, f r)) ((ρs, D s) - (r, f r)) +
        (ρs - r) * (D s - f r) := by
    simpa using prodObj_add (r, f r) ((ρs, D s) - (r, f r))
  have hρ_lip : |ρs - r| ≤ s * L_ρ := by
    have hρs_eq : ρs = ∑ k : C, μ k * N (z s k) := tildeR_vecInv_eq_on_rPolicyBox hass μ hzs
    have hr_eq : r = ∑ k : C, μ k * N (x k) := hRr.symm
    rw [hρs_eq, hr_eq, ← Finset.sum_sub_distrib]
    calc |∑ k : C, (μ k * N (z s k) - μ k * N (x k))|
        ≤ ∑ k : C, |μ k * (N (z s k) - N (x k))| := by
          simpa [mul_sub] using Finset.abs_sum_le_sum_abs
            (fun k ↦ μ k * (N (z s k) - N (x k))) Finset.univ
      _ ≤ ∑ k : C, μ k * (s * N (y k - x k)) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hM.mu_nonneg k)]
          refine mul_le_mul_of_nonneg_left ?_ (hM.mu_nonneg k)
          have hzk : z s k - x k = s • (y k - x k) := by
            ext j; simp [z]; ring
          exact (hass.hN.abs_sub_le (z s k) (x k)).trans_eq
            (by rw [hzk, hass.hN.smul, abs_of_pos hs_Ioo.1])
      _ = s * L_ρ := by
          simp only [L_ρ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_diff : -(s * (L_ρ * |D s - f r|)) ≤
      tildeT N h q_max d_dur μ (z s) - tildeT N h q_max d_dur μ x := by
    have habs_prod : |(ρs - r) * (D s - f r)| ≤ s * (L_ρ * |D s - f r|) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hρ_lip (abs_nonneg _)
    have hneg_le : -(s * (L_ρ * |D s - f r|)) ≤ (ρs - r) * (D s - f r) :=
      neg_le_of_abs_le habs_prod
    rw [hTzs, hTx, optWctCurve_eq_prodObj, hprod_id]
    linarith
  have hupper : tildeT N h q_max d_dur μ (z s) - tildeT N h q_max d_dur μ x ≤ -c * s := by
    linarith [hs_dec]
  nlinarith [hs_Ioo.1, hs_err]

private lemma isMinOn_tildeT_of_stationary_derivs (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hL : optWctLeftDeriv q_max N h d_dur μ r ≤ 0)
    (hR : 0 ≤ optWctRightDeriv q_max N h d_dur μ r)
    {rv₀ : C → Fin m → ℝ} (_hrv₀ : rv₀ ∈ RPolicyBox C m h q_max)
    (hR₀ : tildeR N h μ (fun c ↦ vecInv q_max h (rv₀ c)) = r)
    (hD₀ : tildeD d_dur μ (fun c ↦ vecInv q_max h (rv₀ c)) =
      optDelayCurve q_max N h d_dur μ r) :
    IsMinOn (tildeT N h q_max d_dur μ) (RPolicyBox C m h q_max) rv₀ := by
  have hmin_t : IsMinOn (optWctCurve q_max N h d_dur μ)
      (Set.Icc (rMin N h) (rMax N h q_max)) r := fun r' hr' ↦ by
    rcases eq_or_ne r' r with rfl | hne
    · exact le_rfl
    · exact (optWctCurve_lt_of_stationary_derivs hass hd hM hstat hr hL hR hr' hne).le
  intro y hy
  let πy : C → Fin m → ℝ := fun c ↦ vecInv q_max h (y c)
  have hπy : IsStationaryPolicy q_max πy := fun c ↦ hass.vecInv_mem_compVecSet (y c)
  have hy_mem : (tildeR N h μ πy, tildeD d_dur μ πy) ∈ convFeasibleSet q_max N h d_dur μ :=
    subset_convFeasibleSet _ _ _ _ _ ⟨πy, hπy, rfl⟩
  have hT₀ : tildeT N h q_max d_dur μ rv₀ = optWctCurve q_max N h d_dur μ r := by
    rw [tildeT_def, wctProxy_apply, hR₀, hD₀, optWctCurve_apply]
  rw [hT₀, optWctCurve_eq_prodObj]
  exact ((isMinOn_prodObj_convFeasibleSet_iff_optWctCurve hass hd hM hr).mpr hmin_t) hy_mem

/-- Guarded directional stationarity of `tildeT` along an optimal policy curve `rv` at a
stationary point `r` (`optWctLeftDeriv r ≤ 0` and `0 ≤ optWctRightDeriv r`, encoding `claim:tL=0`
from `main.tex` L2137–2149): assuming `DifferentiableAt ℝ tildeT (rv r)` (which can fail for
non-smooth monotone norms such as `ℓ_∞`), if `rv r ∈ interior (RPolicyBox C m h q_max)` then
`fderiv ℝ tildeT (rv r) = 0`; and at interior `r` (`rMin < r` or `r < rMax`) along one-sided
curve derivatives `vL, vR`, `fderiv ℝ tildeT (rv r) vL ≤ 0` and `0 ≤ fderiv ℝ tildeT (rv r) vR`.
Literal unguarded failures at boundary `r = rMin` and under `ℓ_∞` are proved in
`erratum_claim_tL0_boundary_and_nonsmooth` (`ErrataStationary.lean`, `README.md#formalization-notes`
§6). -/
theorem claim_tildeT_stationary_of_optWctDeriv (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {r : ℝ} (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hL : optWctLeftDeriv q_max N h d_dur μ r ≤ 0)
    (hR : 0 ≤ optWctRightDeriv q_max N h d_dur μ r)
    {rv : ℝ → C → Fin m → ℝ}
    (hrv_box : MapsTo rv (Set.Icc (rMin N h) (rMax N h q_max)) (RPolicyBox C m h q_max))
    (hR_rv : tildeR N h μ (fun c ↦ vecInv q_max h (rv r c)) = r)
    (hD_rv : tildeD d_dur μ (fun c ↦ vecInv q_max h (rv r c)) =
      optDelayCurve q_max N h d_dur μ r)
    (hdif : DifferentiableAt ℝ (tildeT N h q_max d_dur μ) (rv r)) :
    (rv r ∈ interior (RPolicyBox C m h q_max) →
      fderiv ℝ (tildeT N h q_max d_dur μ) (rv r) = 0) ∧
    (∀ vL : C → Fin m → ℝ, rMin N h < r → HasDerivWithinAt rv vL (Set.Iio r) r →
      fderiv ℝ (tildeT N h q_max d_dur μ) (rv r) vL ≤ 0) ∧
    (∀ vR : C → Fin m → ℝ, r < rMax N h q_max → HasDerivWithinAt rv vR (Set.Ioi r) r →
      0 ≤ fderiv ℝ (tildeT N h q_max d_dur μ) (rv r) vR) := by
  set T := tildeT N h q_max d_dur μ
  have hmin : IsMinOn T (RPolicyBox C m h q_max) (rv r) :=
    isMinOn_tildeT_of_stationary_derivs hass hd hM hstat hr hL hR (hrv_box hr) hR_rv hD_rv
  refine ⟨fun hint ↦ (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hint)).fderiv_eq_zero,
    fun vL ha_lt hvL ↦ ?_, fun vR hb_gt hvR ↦ ?_⟩
  · have hcomp : HasDerivWithinAt (T ∘ rv) (fderiv ℝ T (rv r) vL) (Set.Iio r) r :=
      hdif.hasFDerivAt.comp_hasDerivWithinAt r hvL
    refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hcomp) ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with r' hr'
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hmin (hrv_box ⟨hr'.1.le, hr'.2.le.trans hr.2⟩))) (sub_neg.mpr hr'.2).le
  · have hcomp : HasDerivWithinAt (T ∘ rv) (fderiv ℝ T (rv r) vR) (Set.Ioi r) r :=
      hdif.hasFDerivAt.comp_hasDerivWithinAt r hvR
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hcomp) ?_
    filter_upwards [Ioo_mem_nhdsGT hb_gt] with r' hr'
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin (hrv_box ⟨hr.1.trans hr'.1.le, hr'.2.le⟩)))
      (sub_pos.mpr hr'.1).le

private lemma stationary_derivs_of_isMinOn_optWctCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hmin : IsMinOn (optWctCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) r) :
    optWctLeftDeriv q_max N h d_dur μ r ≤ 0 ∧
      0 ≤ optWctRightDeriv q_max N h d_dur μ r := by
  set a := rMin N h; set b := rMax N h q_max; set t := optWctCurve q_max N h d_dur μ
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hr.1 with hreq | ha_lt
    · rw [← hreq, optWctLeftDeriv_apply, optDelayLeftDeriv_of_le le_rfl,
        EReal.coe_mul_bot_of_pos hass.rMin_pos]
      simp
    · obtain ⟨dL, _, _, hWL, _, htL⟩ :=
        exists_hasDerivWithinAt_Iio_optDelayCurve hass hd hM ⟨ha_lt, hr.2⟩
      rw [hWL, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp htL) ?_
      filter_upwards [Ioo_mem_nhdsLT ha_lt] with r' hr'
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hmin ⟨hr'.1.le, hr'.2.le.trans hr.2⟩)) (sub_neg.mpr hr'.2).le
  · rcases eq_or_lt_of_le hr.2 with hreq | hb_gt
    · rw [hreq, optWctRightDeriv_apply, optDelayRightDeriv_of_ge le_rfl, mul_zero, add_zero,
        ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact (optDelayCurve_pos hass hd hM ⟨hass.rMin_lt_rMax.le, le_rfl⟩).le
    · refine ge_of_tendsto (tendsto_optWctRightDeriv hass hd hM ⟨hr.1, hb_gt⟩) ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb_gt)] with δ hδ
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact div_nonneg (sub_nonneg.mpr
        (hmin ⟨hr.1.trans (lt_add_of_pos_right r hδ.1).le, by linarith [hδ.2]⟩)) hδ.1.le

/-- Existence and uniqueness of `r ∈ [rMin N h, rMax N h q_max]` satisfying
`optWctLeftDeriv r ≤ 0` and `0 ≤ optWctRightDeriv r`. -/
theorem existsUnique_optWctDeriv_stationary (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    ∃! r, r ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
      optWctLeftDeriv q_max N h d_dur μ r ≤ 0 ∧
        0 ≤ optWctRightDeriv q_max N h d_dur μ r := by
  obtain ⟨r₀, hr₀, hmin₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hass.rMin_lt_rMax.le) (continuousOn_optWctCurve hass hd hM)
  obtain ⟨hL₀, hR₀⟩ := stationary_derivs_of_isMinOn_optWctCurve hass hd hM hr₀ hmin₀
  refine ⟨r₀, ⟨hr₀, hL₀, hR₀⟩, fun r₁ ⟨hr₁, hL₁, hR₁⟩ ↦ ?_⟩
  by_contra hne
  exact lt_asymm
    (optWctCurve_lt_of_stationary_derivs hass hd hM hstat hr₀ hL₀ hR₀ hr₁ hne)
    (optWctCurve_lt_of_stationary_derivs hass hd hM hstat hr₁ hL₁ hR₁ hr₀ (Ne.symm hne))

/-- Existence and uniqueness of the FFW fixed point in `convFeasibleSet` under
`StrictPseudoconvexStationaryAssump`. -/
theorem existsUnique_isFFWFixedPoint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    ∃! x_star, IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x_star := by
  obtain ⟨r₀, ⟨hr₀, hL₀, hR₀⟩, huniq⟩ :=
    existsUnique_optWctDeriv_stationary hass hd hM hstat
  refine ⟨(r₀, optDelayCurve q_max N h d_dur μ r₀),
    (isFFWFixedPoint_optDelayCurve_iff hass hd hM hr₀).mpr ⟨hL₀, hR₀⟩, fun x hx ↦ ?_⟩
  obtain ⟨hx_Icc, hxeq⟩ := eq_optDelayCurve_of_isFFWFixedPoint hass hd hM hx
  have hfp' : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
      (x.1, optDelayCurve q_max N h d_dur μ x.1) := hxeq ▸ hx
  obtain ⟨hL, hR⟩ := (isFFWFixedPoint_optDelayCurve_iff hass hd hM hx_Icc).mp hfp'
  have hr_eq : x.1 = r₀ := huniq x.1 ⟨hx_Icc, hL, hR⟩
  exact hxeq.trans (by rw [hr_eq])

end UniqueStationaryAndGlobalMin

/-- One-client one-network-state (`m = 1`, `[Subsingleton C]`) existence and uniqueness of the FFW
fixed point in `convFeasibleSet` under `RadialUniqueStationaryAssump` and `C²` regularity of
`tildeT`. -/
theorem existsUnique_isFFWFixedPoint_1c1ns {C : Type*} [Fintype C] [DecidableEq C]
    [Subsingleton C] {q_max : ℝ} {N : (Fin 1 → ℝ) → ℝ} {h : ℝ → ℝ}
    {d_dur : (Fin 1 → ℝ) → C → ℝ} {M : Matrix C C ℝ} {μ : C → ℝ}
    (hass : ErrorSuffStatAssump 1 q_max N h) (hd : CommDelayAssump 1 q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ)
    (hC2 : ContDiffOn ℝ 2 (tildeT N h q_max d_dur μ) (RPolicyBox C 1 h q_max))
    (hrad : RadialUniqueStationaryAssump C 1 q_max N h d_dur μ) :
    ∃! x_star, IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x_star :=
  existsUnique_isFFWFixedPoint hass hd hM
    (strictPseudoconvexStationaryAssump_of_radial_1c1ns hass hC2 hrad)

/-- Canonical FFW stationary point `x* ∈ convFeasibleSet`, selected via Hilbert's epsilon operator
from the FFW fixed-point predicate on `convFeasibleSet`. -/
def ffwStationaryPoint {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : ℝ × ℝ :=
  Classical.epsilon (fun x ↦ IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x)

theorem ffwStationaryPoint_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    ffwStationaryPoint q_max N h d_dur μ =
      Classical.epsilon (fun x ↦ IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x) := by rfl

section FFWStationaryPointAPI
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
variable {M : Matrix C C ℝ} {μ : C → ℝ}

/-- `ffwStationaryPoint` is an FFW fixed point on `convFeasibleSet`. -/
theorem ffwStationaryPoint_spec (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
      (ffwStationaryPoint q_max N h d_dur μ) := by
  obtain ⟨x₀, hx₀, _⟩ := existsUnique_isFFWFixedPoint hass hd hM hstat
  rw [ffwStationaryPoint_def]
  exact Classical.epsilon_spec
    (p := fun x ↦ IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x) ⟨x₀, hx₀⟩

/-- A point `x` is an FFW fixed point on `convFeasibleSet` if and only if
`x = ffwStationaryPoint`. -/
theorem isFFWFixedPoint_iff_eq_ffwStationaryPoint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) {x : ℝ × ℝ} :
    IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x ↔
      x = ffwStationaryPoint q_max N h d_dur μ := by
  obtain ⟨x₀, _, huniq⟩ := existsUnique_isFFWFixedPoint hass hd hM hstat
  have hspec := ffwStationaryPoint_spec hass hd hM hstat
  exact ⟨fun hx ↦ (huniq x hx).trans (huniq _ hspec).symm, fun hxeq ↦ hxeq ▸ hspec⟩

/-- Curve representation of `ffwStationaryPoint` along `optDelayCurve` over `[rMin, rMax]`. -/
theorem ffwStationaryPoint_eq (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    (ffwStationaryPoint q_max N h d_dur μ).1 ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
      ffwStationaryPoint q_max N h d_dur μ =
        ((ffwStationaryPoint q_max N h d_dur μ).1,
          optDelayCurve q_max N h d_dur μ (ffwStationaryPoint q_max N h d_dur μ).1) :=
  eq_optDelayCurve_of_isFFWFixedPoint hass hd hM (ffwStationaryPoint_spec hass hd hM hstat)

/-- Full stationary-optimality theorem for the FFW process: `ffwStationaryPoint` is the unique FFW
fixed point in `convFeasibleSet`, belongs to the deterministic `feasibleSet`, globally minimizes
`prodObj` over both `feasibleSet` and `convFeasibleSet` (strictly uniquely on `convFeasibleSet`),
and is attained by an optimal deterministic stationary policy `π_star` minimizing `wctProxy`. -/
theorem existsUnique_isFFWFixedPoint_and_isMinOn (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ) :
    (∃! x_star, IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x_star) ∧
      ffwStationaryPoint q_max N h d_dur μ ∈ feasibleSet q_max N h d_dur μ ∧
      IsMinOn prodObj (feasibleSet q_max N h d_dur μ)
        (ffwStationaryPoint q_max N h d_dur μ) ∧
      IsMinOn prodObj (convFeasibleSet q_max N h d_dur μ)
        (ffwStationaryPoint q_max N h d_dur μ) ∧
      (∀ y ∈ convFeasibleSet q_max N h d_dur μ,
        prodObj y ≤ prodObj (ffwStationaryPoint q_max N h d_dur μ) →
          y = ffwStationaryPoint q_max N h d_dur μ) ∧
      (∃ π_star : C → Fin m → ℝ, IsStationaryPolicy q_max π_star ∧
        ffwStationaryPoint q_max N h d_dur μ =
          (tildeR N h μ π_star, tildeD d_dur μ π_star) ∧
        IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) := by
  obtain ⟨hr_star, hx_eq⟩ := ffwStationaryPoint_eq hass hd hM hstat
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  have hr_s : x_star.1 ∈ Set.Icc (rMin N h) (rMax N h q_max) := hr_star
  have hx_s : x_star = (x_star.1, optDelayCurve q_max N h d_dur μ x_star.1) := hx_eq
  have hfp_curve : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ)
      (x_star.1, optDelayCurve q_max N h d_dur μ x_star.1) := by
    rw [← hx_s]; exact ffwStationaryPoint_spec hass hd hM hstat
  obtain ⟨hL_star, hR_star⟩ :=
    (isFFWFixedPoint_optDelayCurve_iff hass hd hM hr_s).mp hfp_curve
  have hfeas : x_star ∈ feasibleSet q_max N h d_dur μ := by
    rw [hx_s]; exact optDelayCurve_mem_feasibleSet hass hd hM hr_s
  have hmin_t : IsMinOn (optWctCurve q_max N h d_dur μ)
      (Set.Icc (rMin N h) (rMax N h q_max)) x_star.1 := fun r' hr' ↦ by
    rcases eq_or_ne r' x_star.1 with rfl | hne
    · exact le_rfl
    · exact (optWctCurve_lt_of_stationary_derivs hass hd hM hstat hr_s hL_star hR_star
        hr' hne).le
  have hmin_conv : IsMinOn prodObj (convFeasibleSet q_max N h d_dur μ) x_star := by
    rw [hx_s]
    exact (isMinOn_prodObj_convFeasibleSet_iff_optWctCurve hass hd hM hr_s).mpr hmin_t
  have hmin_feas : IsMinOn prodObj (feasibleSet q_max N h d_dur μ) x_star :=
    fun z hz ↦ hmin_conv (subset_convFeasibleSet _ _ _ _ _ hz)
  have hstrict_uniq : ∀ y ∈ convFeasibleSet q_max N h d_dur μ,
      prodObj y ≤ prodObj x_star → y = x_star := by
    intro y hy hle
    obtain ⟨hy_Icc, hty_le⟩ := optWctCurve_le_prodObj_of_mem_convFeasibleSet hass hd hM hy
    have htx_eq : prodObj x_star = optWctCurve q_max N h d_dur μ x_star.1 := by
      conv_lhs => rw [hx_s]; rw [← optWctCurve_eq_prodObj]
    have hy1_eq : y.1 = x_star.1 := by
      by_contra hne
      have hlt := optWctCurve_lt_of_stationary_derivs hass hd hM hstat hr_s hL_star hR_star
        hy_Icc hne
      linarith
    have hy1_pos : 0 < x_star.1 := hass.rMin_pos.trans_le hr_s.1
    have hy2_ge : optDelayCurve q_max N h d_dur μ x_star.1 ≤ y.2 :=
      hy1_eq ▸ optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hy
    have hy2_le : y.2 ≤ optDelayCurve q_max N h d_dur μ x_star.1 := by
      rw [prodObj_apply, hy1_eq, htx_eq, optWctCurve_apply] at hle
      exact le_of_mul_le_mul_left hle hy1_pos
    have hy_pair : y = (x_star.1, optDelayCurve q_max N h d_dur μ x_star.1) :=
      Prod.ext hy1_eq (le_antisymm hy2_le hy2_ge)
    exact hy_pair.trans hx_s.symm
  obtain ⟨π_star, hπ_star, hx_π⟩ := id hfeas
  refine ⟨existsUnique_isFFWFixedPoint hass hd hM hstat, hfeas, hmin_feas, hmin_conv,
    hstrict_uniq, ⟨π_star, hπ_star, hx_π, fun π hπ ↦ ?_⟩⟩
  have h1 := hmin_feas ⟨π, hπ, rfl⟩
  simpa [wctProxy_apply, prodObj_apply, hx_π] using h1

end FFWStationaryPointAPI

end Papers.arxiv_2301_04430
