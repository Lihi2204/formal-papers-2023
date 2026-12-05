module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Vladimir Dvorkin, Stefanos
   Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud, "Uncertainty-Informed Renewable Energy
   Scheduling: A Scalable Bilevel Framework", arXiv:2312.03868 (v1),
   https://arxiv.org/abs/2312.03868v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03868.BilevelDispatch
public import Papers.arxiv_2312_03868.DayAheadStrongDuality

/-!
# Strong-Duality Single-Level Reformulation of Bilevel Dispatch (`BiD-S`)

This module formalizes Section IV-A of Dongwei Zhao, Vladimir Dvorkin,
Stefanos Delikaraoglou, Alberto J. Lamadrid L., and Audun Botterud, "Uncertainty-Informed
Renewable Energy Scheduling: A Scalable Bilevel Framework" (`arXiv:2312.03868v1`):

1. **Single-level strong-duality reformulation (`BiD-S`)**:
   - `IsBiDSFeasible`, `IsBiDSUnconstrainedFeasible`, `bidSFeasibleSet`, `bidSObjImage`,
     `bidSOptVal`, and `IsBiDSOptimal`: single-level reformulation replacing lower-level day-ahead
     optimality with primal feasibility, dual nonnegativity (`\eqref{eq:duala}`), KKT stationarity
     (`\eqref{eq:stat}`), and strong duality (`\eqref{eq:strongdual}`).
   - `IsBiDKKTFeasible` and `isBiDSFeasible_iff_isBiDKKTFeasible`: equivalence between the
     strong-duality reformulation (`BiD-S`) and the KKT complementary-slackness reformulation
     (`BiD-KKT`).
2. **Exact equivalence between `BiD` and `BiD-S`**:
   - `isBiDFeasible_iff_exists_isBiDSFeasible` and
     `isBiDUnconstrainedFeasible_iff_exists_isBiDSUnconstrainedFeasible`: exact projection and
     dual-lifting equivalence of feasible sets via unconditional day-ahead LP strong duality.
   - `bidObjImage_eq_bidSObjImage`, `bidOptVal_eq_bidSOptVal`, and
     `isBiDOptimal_iff_exists_isBiDSOptimal`: exact equality of attainable system-cost sets,
     infimal expected system costs `S^{\mathrm{BiD}} = S^{\mathrm{BiD\text{-}S}}`, and global
     optima.

## Main declarations

- `IsBiDSFeasible` (`isBiDSFeasible_def`, `isBiDSFeasible_iff`, `bid_bounds`, `da_feasible`,
  `rt_feasible`, `dual_nonneg`, `kkt_stationary`, `strong_duality`, `da_optimal`,
  `to_isBiDFeasible`, `to_isBiDSUnconstrainedFeasible`)
- `IsBiDSUnconstrainedFeasible` (`isBiDSUnconstrainedFeasible_def`,
  `isBiDSUnconstrainedFeasible_iff`, `to_isBiDUnconstrainedFeasible`)
- `IsBiDKKTFeasible` (`isBiDKKTFeasible_def`, `isBiDKKTFeasible_iff`),
  `isBiDSFeasible_iff_isBiDKKTFeasible`, `isBiDFeasible_iff_exists_isBiDKKTFeasible`
- `bidSFeasibleSet` (`_def`, `_apply`, `mem_bidSFeasibleSet_iff`), `bidSObjImage` (`_def`,
  `_apply`, `mem_bidSObjImage_iff`), `bidSOptVal` (`_def`, `_apply`), `IsBiDSOptimal`
  (`isBiDSOptimal_def`, `isBiDSOptimal_iff`, `feasible`, `systemCost_eq_bidSOptVal`,
  `to_isBiDOptimal`)
- `isBiDFeasible_iff_exists_isBiDSFeasible`,
  `isBiDUnconstrainedFeasible_iff_exists_isBiDSUnconstrainedFeasible`,
  `bidObjImage_eq_bidSObjImage`, `bidOptVal_eq_bidSOptVal`,
  `isBiDOptimal_iff_exists_isBiDSOptimal`

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`),
Section IV-A (`\eqref{eq:duala}`, `\eqref{eq:stat}`, `\eqref{eq:strongdual}`, `\eqref{eq:dualobj}`,
and Problem `BiD-S`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2312_03868/ErrataCounterexamples.lean`
for the box constraint `0 \le W_{k,t} \le \overline{W}_k` on upper-level VRES bids and the repaired
day-ahead KKT stationarity and dual objective used in `BiD-S`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_03868

/-! ### 1. Strong-Duality Single-Level Reformulation (`BiD-S`, Section IV-A) -/

section StrongDualityReformulation

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section BiDKKT

variable [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- KKT complementary-slackness single-level reformulation (`\mathrm{BiD\text{-}KKT}`) feasibility
predicate replacing strong duality with `IsDAComplementarySlack`. -/
def IsBiDKKTFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  (∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
    IsDAFeasible P W xDA ∧
    (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
    IsDADualNonneg lam ∧
    IsKKTStationary P lam ∧
    IsDAComplementarySlack P W xDA lam

lemma isBiDKKTFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsBiDKKTFeasible P W xDA y lam =
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        IsDAComplementarySlack P W xDA lam) := rfl

@[simp, grind =] lemma isBiDKKTFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsBiDKKTFeasible P W xDA y lam ↔
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        IsDAComplementarySlack P W xDA lam) := Iff.rfl

end BiDKKT

section BiDSFeasible

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Single-level strong-duality reformulation (`\mathrm{BiD\text{-}S}`)
feasibility predicate replacing lower-level day-ahead optimality with primal feasibility, dual
nonnegativity (`\eqref{eq:duala}`), KKT stationarity (`\eqref{eq:stat}`), and strong duality
(`\eqref{eq:strongdual}`). -/
def IsBiDSFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  (∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
    IsDAFeasible P W xDA ∧
    (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
    IsDADualNonneg lam ∧
    IsKKTStationary P lam ∧
    daCost P xDA = dualObj P W lam

lemma isBiDSFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsBiDSFeasible P W xDA y lam =
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObj P W lam) := rfl

@[simp, grind =] lemma isBiDSFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsBiDSFeasible P W xDA y lam ↔
      ((∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObj P W lam) := Iff.rfl

/-- Unconstrained-bid single-level strong-duality feasibility predicate without box bounds on
`W`. -/
def IsBiDSUnconstrainedFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  IsDAFeasible P W xDA ∧
    (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
    IsDADualNonneg lam ∧
    IsKKTStationary P lam ∧
    daCost P xDA = dualObj P W lam

lemma isBiDSUnconstrainedFeasible_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsBiDSUnconstrainedFeasible P W xDA y lam =
      (IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObj P W lam) := rfl

@[simp, grind =] lemma isBiDSUnconstrainedFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsBiDSUnconstrainedFeasible P W xDA y lam ↔
      (IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObj P W lam) := Iff.rfl

/-- Feasible set of quadruples `(W, xDA, y, lam)` for Problem `BiD-S`. -/
def bidSFeasibleSet (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ((VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ×
      DADual Bus Line ConvUnit VresUnit horizon) :=
  {z | IsBiDSFeasible P z.1 z.2.1 z.2.2.1 z.2.2.2}

lemma bidSFeasibleSet_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSFeasibleSet P = {z | IsBiDSFeasible P z.1 z.2.1 z.2.2.1 z.2.2.2} := rfl

@[simp, grind =] lemma bidSFeasibleSet_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSFeasibleSet P = {z | IsBiDSFeasible P z.1 z.2.1 z.2.2.1 z.2.2.2} := rfl

lemma mem_bidSFeasibleSet_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {z : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ×
      DADual Bus Line ConvUnit VresUnit horizon} :
    z ∈ bidSFeasibleSet P ↔ IsBiDSFeasible P z.1 z.2.1 z.2.2.1 z.2.2.2 := Iff.rfl

section ProjectionsAndEquivalence

variable {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {W : VresUnit → Fin horizon → ℝ}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon}
  {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
  {lam : DADual Bus Line ConvUnit VresUnit horizon}

/-- VRES offer bounds `0 ≤ W_{k,t} ≤ \overline{W}_k` for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.bid_bounds (h : IsBiDSFeasible P W xDA y lam)
    (k : VresUnit) (t : Fin horizon) : 0 ≤ W k t ∧ W k t ≤ P.vresCap k :=
  h.1 k t

/-- Day-ahead primal feasibility for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.da_feasible (h : IsBiDSFeasible P W xDA y lam) : IsDAFeasible P W xDA :=
  h.2.1

/-- Scenario-wise real-time feasibility for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.rt_feasible (h : IsBiDSFeasible P W xDA y lam) (ω : Scenario) :
    IsRTFeasible P xDA ω (y ω) :=
  h.2.2.1 ω

/-- Day-ahead dual nonnegativity for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.dual_nonneg (h : IsBiDSFeasible P W xDA y lam) : IsDADualNonneg lam :=
  h.2.2.2.1

/-- Day-ahead KKT stationarity for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.kkt_stationary (h : IsBiDSFeasible P W xDA y lam) : IsKKTStationary P lam :=
  h.2.2.2.2.1

/-- Zero day-ahead duality gap for a `BiD-S` feasible quadruple. -/
theorem IsBiDSFeasible.strong_duality (h : IsBiDSFeasible P W xDA y lam) :
    daCost P xDA = dualObj P W lam :=
  h.2.2.2.2.2

/-- Lower-level day-ahead optimality for a `BiD-S` feasible quadruple via strong-duality
sufficiency. -/
theorem IsBiDSFeasible.da_optimal (h : IsBiDSFeasible P W xDA y lam) : IsDAOptimal P W xDA :=
  daStrongDuality_implies_optimal h.da_feasible h.dual_nonneg h.kkt_stationary h.strong_duality

/-- Projection from `BiD-S` feasibility to `BiD` feasibility. -/
theorem IsBiDSFeasible.to_isBiDFeasible (h : IsBiDSFeasible P W xDA y lam) :
    IsBiDFeasible P W xDA y :=
  ⟨h.1, h.da_optimal, h.rt_feasible⟩

/-- Every box-constrained `BiD-S` feasible quadruple is unconstrained `BiD-S` feasible. -/
theorem IsBiDSFeasible.to_isBiDSUnconstrainedFeasible (h : IsBiDSFeasible P W xDA y lam) :
    IsBiDSUnconstrainedFeasible P W xDA y lam :=
  h.2

/-- Projection from unconstrained `BiD-S` feasibility to unconstrained `BiD` feasibility. -/
theorem IsBiDSUnconstrainedFeasible.to_isBiDUnconstrainedFeasible
    (h : IsBiDSUnconstrainedFeasible P W xDA y lam) :
    IsBiDUnconstrainedFeasible P W xDA y :=
  ⟨daStrongDuality_implies_optimal h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, h.2.1⟩

/-- Equivalence between `BiD-S` strong-duality feasibility and `BiD-KKT` complementary-slackness
feasibility. -/
theorem isBiDSFeasible_iff_isBiDKKTFeasible :
    IsBiDSFeasible P W xDA y lam ↔ IsBiDKKTFeasible P W xDA y lam := by
  simp only [isBiDSFeasible_iff, isBiDKKTFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_right fun hNonneg ↦ and_congr_right fun hStat ↦ ?_
  exact daStrongDuality_iff_complementarySlack hx hNonneg hStat

/-- **Exact single-level reformulation of `BiD`**: a triple `(W, xDA, y)` is bilevel-feasible if
and only if there exists a day-ahead dual multiplier `lam` making `(W, xDA, y, lam)` feasible for
Problem `BiD-S`. -/
theorem isBiDFeasible_iff_exists_isBiDSFeasible :
    IsBiDFeasible P W xDA y ↔ ∃ lam, IsBiDSFeasible P W xDA y lam := by
  constructor
  · intro h
    obtain ⟨lam, hNonneg, hStat, hEq⟩ := exists_da_kkt_strongDual_of_isDAOptimal h.da_optimal
    exact ⟨lam, h.1, h.da_feasible, h.rt_feasible, hNonneg, hStat, hEq⟩
  · rintro ⟨lam, h⟩
    exact h.to_isBiDFeasible

/-- Exact single-level reformulation of unconstrained `BiD` via unconstrained `BiD-S`. -/
theorem isBiDUnconstrainedFeasible_iff_exists_isBiDSUnconstrainedFeasible :
    IsBiDUnconstrainedFeasible P W xDA y ↔
      ∃ lam, IsBiDSUnconstrainedFeasible P W xDA y lam := by
  constructor
  · intro h
    obtain ⟨lam, hNonneg, hStat, hEq⟩ := exists_da_kkt_strongDual_of_isDAOptimal h.da_optimal
    exact ⟨lam, h.da_feasible, h.rt_feasible, hNonneg, hStat, hEq⟩
  · rintro ⟨lam, h⟩
    exact h.to_isBiDUnconstrainedFeasible

end ProjectionsAndEquivalence

end BiDSFeasible

section BiDKKTEquivalence

/-- Exact KKT complementary-slackness characterization of `BiD` feasibility. -/
theorem isBiDFeasible_iff_exists_isBiDKKTFeasible
    [Finite Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsBiDFeasible P W xDA y ↔ ∃ lam, IsBiDKKTFeasible P W xDA y lam := by
  let : Fintype Bus := Fintype.ofFinite Bus
  rw [isBiDFeasible_iff_exists_isBiDSFeasible]
  exact exists_congr fun _ ↦ isBiDSFeasible_iff_isBiDKKTFeasible

end BiDKKTEquivalence

section BiDSOpt

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Set of expected system cost values attained by `BiD-S` feasible quadruples. -/
noncomputable def bidSObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    Set ℝ :=
  (fun z ↦ systemCost P z.2.1 z.2.2.1) '' bidSFeasibleSet P

lemma bidSObjImage_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSObjImage P = (fun z ↦ systemCost P z.2.1 z.2.2.1) '' bidSFeasibleSet P := rfl

@[simp, grind =] lemma bidSObjImage_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSObjImage P = (fun z ↦ systemCost P z.2.1 z.2.2.1) '' bidSFeasibleSet P := rfl

lemma mem_bidSObjImage_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon} {r : ℝ} :
    r ∈ bidSObjImage P ↔
      ∃ W xDA y lam, IsBiDSFeasible P W xDA y lam ∧ systemCost P xDA y = r := by
  constructor
  · rintro ⟨⟨W, xDA, y, lam⟩, hz, rfl⟩
    exact ⟨W, xDA, y, lam, hz, rfl⟩
  · rintro ⟨W, xDA, y, lam, h, rfl⟩
    exact ⟨(W, xDA, y, lam), h, rfl⟩

/-- Optimal expected system cost of Problem `BiD-S`. -/
noncomputable def bidSOptVal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) : ℝ :=
  sInf (bidSObjImage P)

lemma bidSOptVal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSOptVal P = sInf (bidSObjImage P) := rfl

@[simp, grind =] lemma bidSOptVal_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidSOptVal P = sInf (bidSObjImage P) := rfl

/-- Optimality predicate for Problem `BiD-S`. -/
def IsBiDSOptimal (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  IsBiDSFeasible P W xDA y lam ∧
    IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2.1) (bidSFeasibleSet P) (W, xDA, y, lam)

lemma isBiDSOptimal_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    IsBiDSOptimal P W xDA y lam =
      (IsBiDSFeasible P W xDA y lam ∧
        IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2.1) (bidSFeasibleSet P) (W, xDA, y, lam)) := rfl

@[simp, grind =] lemma isBiDSOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon} :
    IsBiDSOptimal P W xDA y lam ↔
      (IsBiDSFeasible P W xDA y lam ∧
        IsMinOn (fun z ↦ systemCost P z.2.1 z.2.2.1) (bidSFeasibleSet P) (W, xDA, y, lam)) :=
  Iff.rfl

/-- Equality of objective value sets `bidObjImage P = bidSObjImage P` between `BiD` and
`BiD-S`. -/
theorem bidObjImage_eq_bidSObjImage
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidObjImage P = bidSObjImage P := by
  ext r
  simp only [mem_bidObjImage_iff, mem_bidSObjImage_iff]
  constructor
  · rintro ⟨W, xDA, y, h, rfl⟩
    obtain ⟨lam, hS⟩ := isBiDFeasible_iff_exists_isBiDSFeasible.mp h
    exact ⟨W, xDA, y, lam, hS, rfl⟩
  · rintro ⟨W, xDA, y, lam, hS, rfl⟩
    exact ⟨W, xDA, y, hS.to_isBiDFeasible, rfl⟩

/-- Equality of infimal system costs `S^{\mathrm{BiD}} = S^{\mathrm{BiD\text{-}S}}`. -/
theorem bidOptVal_eq_bidSOptVal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon) :
    bidOptVal P = bidSOptVal P := by
  rw [bidOptVal_apply, bidSOptVal_apply, bidObjImage_eq_bidSObjImage]

/-- Under physical market parameters and no-arbitrage costs, `bidSObjImage P` is bounded below. -/
theorem bddBelow_bidSObjImage (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (bidSObjImage P) := by
  rw [← bidObjImage_eq_bidSObjImage]
  exact bddBelow_bidObjImage P hPhys hCost

/-- A `BiD-S` optimal quadruple is `BiD-S` feasible. -/
theorem IsBiDSOptimal.feasible {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (h : IsBiDSOptimal P W xDA y lam) : IsBiDSFeasible P W xDA y lam :=
  h.1

/-- The expected system cost of a `BiD-S` optimal quadruple equals `bidSOptVal P`. -/
theorem IsBiDSOptimal.systemCost_eq_bidSOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (h : IsBiDSOptimal P W xDA y lam) :
    systemCost P xDA y = bidSOptVal P :=
  (Optimization.sInf_eq_value_of_isMinOn h.2 h.1).symm

/-- Projection from `BiD-S` optimality to `BiD` optimality. -/
theorem IsBiDSOptimal.to_isBiDOptimal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (h : IsBiDSOptimal P W xDA y lam) :
    IsBiDOptimal P W xDA y := by
  refine ⟨h.1.to_isBiDFeasible, isMinOn_iff.mpr fun ⟨W', xDA', y'⟩ hz ↦ ?_⟩
  obtain ⟨lam', hS'⟩ := isBiDFeasible_iff_exists_isBiDSFeasible.mp hz
  exact isMinOn_iff.mp h.2 (W', xDA', y', lam') hS'

/-- **Equivalence of global optima between `BiD` and `BiD-S`**: `(W, xDA, y)` is optimal for
`BiD` if and only if there exists `lam` such that `(W, xDA, y, lam)` is optimal for `BiD-S`. -/
theorem isBiDOptimal_iff_exists_isBiDSOptimal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsBiDOptimal P W xDA y ↔ ∃ lam, IsBiDSOptimal P W xDA y lam := by
  constructor
  · intro h
    obtain ⟨lam, hS⟩ := isBiDFeasible_iff_exists_isBiDSFeasible.mp h.1
    refine ⟨lam, hS, isMinOn_iff.mpr fun ⟨W', xDA', y', lam'⟩ hz ↦ ?_⟩
    exact isMinOn_iff.mp h.2 (W', xDA', y') hz.to_isBiDFeasible
  · rintro ⟨lam, h⟩
    exact h.to_isBiDOptimal

end BiDSOpt

end StrongDualityReformulation

end Papers.arxiv_2312_03868
