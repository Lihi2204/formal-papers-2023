module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemoryModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Memory Integral System, Admissible Function Set, Cutoff Time, and Operator $\mathcal{T}$

Formalization in Lean 4 (under standard Lean axioms) of the operator setup in Appendix
Subsection "Existence and uniqueness of solutions II" of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.IsMemoryIntegralSolutionOn`,
  `Papers.arxiv_2309_00660.IsMemoryIntegralSolution`,
  `Papers.arxiv_2309_00660.IsMemoryIntegralSolution.toOn`.
* `Papers.arxiv_2309_00660.IsMemoryAdmissibleOn`,
  `Papers.arxiv_2309_00660.memoryAdmissibleSetOn`,
  `Papers.arxiv_2309_00660.IsMemoryAdmissible`,
  `Papers.arxiv_2309_00660.memoryAdmissibleSet`,
  `Papers.arxiv_2309_00660.IsMemoryAdmissible.toOn`.
* `Papers.arxiv_2309_00660.fireSpreadingFlux_nonneg`,
  `Papers.arxiv_2309_00660.fireSpreadingFlux_le_mul`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_nonneg`,
  `Papers.arxiv_2309_00660.monotoneOn_cumulativeIgnitedDensity`,
  `Papers.arxiv_2309_00660.continuousOn_cumulativeIgnitedDensity`.
* `Papers.arxiv_2309_00660.memoryCutoffTime`,
  `Papers.arxiv_2309_00660.memoryCutoffIndicator`,
  `Papers.arxiv_2309_00660.measurable_memoryCutoffIndicator_left`,
  `Papers.arxiv_2309_00660.intervalIntegrable_mul_memoryCutoffIndicator`,
  `Papers.arxiv_2309_00660.memoryCutoffTime_eq_coe_spec`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_lt_of_memoryCutoffTime_eq_top`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_le_of_le_memoryCutoffTime`,
  `Papers.arxiv_2309_00660.le_memoryCutoffTime_of_cumulativeIgnitedDensity_lt`.
* `Papers.arxiv_2309_00660.memoryOperatorRG`, `Papers.arxiv_2309_00660.memoryOperatorRF`,
  `Papers.arxiv_2309_00660.memoryOperatorTF`, `Papers.arxiv_2309_00660.memoryOperatorTG`,
  `Papers.arxiv_2309_00660.memoryOperatorT`,
  `Papers.arxiv_2309_00660.memoryOperatorRG_RF_eq_of_le_memoryCutoffTime`,
  `Papers.arxiv_2309_00660.memoryOperatorTG_eq_zero_of_ge_cutoff`,
  `Papers.arxiv_2309_00660.memoryOperatorRG_eq_min`,
  `Papers.arxiv_2309_00660.memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le`,
  `Papers.arxiv_2309_00660.isMemoryIntegralSolution_iff_isFixedPt_memoryOperatorT`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_le_of_memoryAdmissible`,
  `Papers.arxiv_2309_00660.memoryCutoffIndicator_mul_psiG_eq`,
  `Papers.arxiv_2309_00660.memoryOperatorT_eq_uncut_of_short_time`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions II" (`\label{evolutionFG}`, lines 846–854, 1264–1293):
  - Memory integral solution predicates: `IsMemoryIntegralSolutionOn`,
    `IsMemoryIntegralSolution`, `IsMemoryIntegralSolution.toOn`.
  - Admissible function set $S$ (lines 1265–1271): `IsMemoryAdmissibleOn`,
    `memoryAdmissibleSetOn`, `IsMemoryAdmissible`, `memoryAdmissibleSet`,
    `IsMemoryAdmissible.toOn`, `IsMemoryAdmissibleOn.psiG_le_zero`,
    `IsMemoryAdmissible.psiG_le_zero`.
  - Flux bounds and monotonicity of $I(t, \mathbf{x})$ (line 1274): `fireSpreadingFlux_nonneg`,
    `fireSpreadingFlux_le_mul`, `cumulativeIgnitedDensity_nonneg`,
    `monotoneOn_cumulativeIgnitedDensity`, `continuousOn_cumulativeIgnitedDensity`.
  - Cutoff time $T(\mathbf{x})$ and indicator $\eta(t, \mathbf{x})$ (lines 1274–1284):
    `memoryCutoffTime`, `memoryCutoffIndicator`, `measurable_memoryCutoffIndicator_left`,
    `intervalIntegrable_mul_memoryCutoffIndicator`, `memoryCutoffTime_eq_coe_spec`,
    `cumulativeIgnitedDensity_lt_of_memoryCutoffTime_eq_top`,
    `cumulativeIgnitedDensity_le_of_le_memoryCutoffTime`,
    `le_memoryCutoffTime_of_cumulativeIgnitedDensity_lt`.
  - Cutoff operators $R_G, R_F, \mathcal{T}$, fixed-point equivalence, and short-time uncut
    reduction (lines 1287–1293): `memoryOperatorRG`, `memoryOperatorRF`, `memoryOperatorTF`,
    `memoryOperatorTG`, `memoryOperatorT`, `memoryOperatorRG_RF_eq_of_le_memoryCutoffTime`,
    `memoryOperatorTG_eq_zero_of_ge_cutoff`, `memoryOperatorRG_eq_min`,
    `memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le`,
    `isMemoryIntegralSolution_iff_isFixedPt_memoryOperatorT`,
    `cumulativeIgnitedDensity_le_of_memoryAdmissible`, `memoryCutoffIndicator_mul_psiG_eq`,
    `memoryOperatorT_eq_uncut_of_short_time`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Memory integral system, admissible set $S$, cutoff time, and $\mathcal{T}$ -/

section MemorySystemAndCutoff

variable {X : Type*} [MeasurableSpace X]

private lemma intervalIntegrable_of_nonneg_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (hf b (ha.trans hab)).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)

/-- Solution of the nonlinear memory integral system on $[0, T_{\mathrm{hor}}]$ with
initial densities $(\psi^F_0, \psi^G_0)$. -/
structure IsMemoryIntegralSolutionOn (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF0 psiG0 : X → ℝ) (T_hor : ℝ) (psiF psiG : ℝ → X → ℝ) : Prop where
  /-- Initial firing-tree density equals $\psi^F_0$. -/
  init_F : ∀ x, psiF 0 x = psiF0 x
  /-- Initial green-tree density equals $\psi^G_0$. -/
  init_G : ∀ x, psiG 0 x = psiG0 x
  /-- Firing-tree Volterra integral equation on $[0, T_{\mathrm{hor}}]$. -/
  eq_F : ∀ t ∈ Icc 0 T_hor, ∀ x,
    psiF t x = psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x
  /-- Green-tree depletion integral equation on $[0, T_{\mathrm{hor}}]$. -/
  eq_G : ∀ t ∈ Icc 0 T_hor, ∀ x,
    psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x

/-- Field-level unfolding of `IsMemoryIntegralSolutionOn`. -/
@[simp, grind =]
theorem isMemoryIntegralSolutionOn_iff (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF0 psiG0 : X → ℝ) (T_hor : ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 T_hor psiF psiG ↔
      (∀ x, psiF 0 x = psiF0 x) ∧ (∀ x, psiG 0 x = psiG0 x) ∧
        (∀ t ∈ Icc 0 T_hor, ∀ x,
          psiF t x = psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x) ∧
        (∀ t ∈ Icc 0 T_hor, ∀ x,
          psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :=
  ⟨fun h ↦ ⟨h.init_F, h.init_G, h.eq_F, h.eq_G⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Global solution on $[0, \infty)$ of the nonlinear memory integral system with initial
densities $(\psi^F_0, \psi^G_0)$. -/
structure IsMemoryIntegralSolution (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF0 psiG0 : X → ℝ) (psiF psiG : ℝ → X → ℝ) : Prop where
  /-- Initial firing-tree density equals $\psi^F_0$. -/
  init_F : ∀ x, psiF 0 x = psiF0 x
  /-- Initial green-tree density equals $\psi^G_0$. -/
  init_G : ∀ x, psiG 0 x = psiG0 x
  /-- Firing-tree Volterra integral equation for all $t \ge 0$. -/
  eq_F : ∀ t ≥ 0, ∀ x,
    psiF t x = psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x
  /-- Green-tree depletion integral equation for all $t \ge 0$. -/
  eq_G : ∀ t ≥ 0, ∀ x,
    psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x

/-- Field-level unfolding of `IsMemoryIntegralSolution`. -/
@[simp, grind =]
theorem isMemoryIntegralSolution_iff (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF0 psiG0 : X → ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsMemoryIntegralSolution μ W pi psiF0 psiG0 psiF psiG ↔
      (∀ x, psiF 0 x = psiF0 x) ∧ (∀ x, psiG 0 x = psiG0 x) ∧
        (∀ t ≥ 0, ∀ x,
          psiF t x = psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x) ∧
        (∀ t ≥ 0, ∀ x,
          psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :=
  ⟨fun h ↦ ⟨h.init_F, h.init_G, h.eq_F, h.eq_G⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every global solution of the memory integral system restricts to a finite-horizon solution
on $[0, T_{\mathrm{hor}}]$. -/
theorem IsMemoryIntegralSolution.toOn {μ : Measure X} {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    (h : IsMemoryIntegralSolution μ W pi psiF0 psiG0 psiF psiG) (T_hor : ℝ) :
    IsMemoryIntegralSolutionOn μ W pi psiF0 psiG0 T_hor psiF psiG :=
  ⟨h.init_F, h.init_G, fun t ht x ↦ h.eq_F t ht.1 x, fun t ht x ↦ h.eq_G t ht.1 x⟩

/-- Finite-horizon admissible function set $S_{T_{\mathrm{hor}}}$ on $[0, T_{\mathrm{hor}}]$
with spatially varying bound $M : X \to \mathbb{R}$ and initial datum $(\psi^F_0, \psi^G_0)$
satisfying $\psi^F_0(\mathbf{x}) + \psi^G_0(\mathbf{x}) = M(\mathbf{x})$. -/
structure IsMemoryAdmissibleOn (M psiF0 psiG0 : X → ℝ) (T_hor : ℝ)
    (psiF psiG : ℝ → X → ℝ) : Prop where
  /-- Time continuity of $\psi^F(\cdot, \mathbf{x})$ on $[0, T_{\mathrm{hor}}]$. -/
  continuousOn_F : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Icc 0 T_hor)
  /-- Time continuity of $\psi^G(\cdot, \mathbf{x})$ on $[0, T_{\mathrm{hor}}]$. -/
  continuousOn_G : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Icc 0 T_hor)
  /-- Spatial measurability of $\psi^F(t, \cdot)$ for each $t \in [0, T_{\mathrm{hor}}]$. -/
  measurable_F : ∀ t ∈ Icc 0 T_hor, Measurable (psiF t)
  /-- Spatial measurability of $\psi^G(t, \cdot)$ for each $t \in [0, T_{\mathrm{hor}}]$. -/
  measurable_G : ∀ t ∈ Icc 0 T_hor, Measurable (psiG t)
  /-- Monotone nonincreasingness of $\psi^G(\cdot, \mathbf{x})$ on $[0, T_{\mathrm{hor}}]$. -/
  antitoneOn_G : ∀ x, AntitoneOn (fun t ↦ psiG t x) (Icc 0 T_hor)
  /-- Pointwise nonnegativity and upper bound $M(\mathbf{x})$ for $\psi^F$. -/
  bounds_F : ∀ t ∈ Icc 0 T_hor, ∀ x, 0 ≤ psiF t x ∧ psiF t x ≤ M x
  /-- Pointwise nonnegativity and upper bound $M(\mathbf{x})$ for $\psi^G$. -/
  bounds_G : ∀ t ∈ Icc 0 T_hor, ∀ x, 0 ≤ psiG t x ∧ psiG t x ≤ M x
  /-- Initial firing-tree density equals $\psi^F_0$. -/
  init_F : ∀ x, psiF 0 x = psiF0 x
  /-- Initial green-tree density equals $\psi^G_0$. -/
  init_G : ∀ x, psiG 0 x = psiG0 x
  /-- Initial total density equals $M(\mathbf{x})$. -/
  init_sum : ∀ x, psiF 0 x + psiG 0 x = M x

/-- Field-level unfolding of `IsMemoryAdmissibleOn`. -/
@[simp, grind =]
theorem isMemoryAdmissibleOn_iff (M psiF0 psiG0 : X → ℝ) (T_hor : ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsMemoryAdmissibleOn M psiF0 psiG0 T_hor psiF psiG ↔
      (∀ x, ContinuousOn (fun t ↦ psiF t x) (Icc 0 T_hor)) ∧
      (∀ x, ContinuousOn (fun t ↦ psiG t x) (Icc 0 T_hor)) ∧
      (∀ t ∈ Icc 0 T_hor, Measurable (psiF t)) ∧
      (∀ t ∈ Icc 0 T_hor, Measurable (psiG t)) ∧
      (∀ x, AntitoneOn (fun t ↦ psiG t x) (Icc 0 T_hor)) ∧
      (∀ t ∈ Icc 0 T_hor, ∀ x, 0 ≤ psiF t x ∧ psiF t x ≤ M x) ∧
      (∀ t ∈ Icc 0 T_hor, ∀ x, 0 ≤ psiG t x ∧ psiG t x ≤ M x) ∧
      (∀ x, psiF 0 x = psiF0 x) ∧ (∀ x, psiG 0 x = psiG0 x) ∧
      (∀ x, psiF 0 x + psiG 0 x = M x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Finite-horizon admissible set $S_{T_{\mathrm{hor}}}$ as a set of pairs $(\psi^F, \psi^G)$. -/
def memoryAdmissibleSetOn (M psiF0 psiG0 : X → ℝ) (T_hor : ℝ) :
    Set ((ℝ → X → ℝ) × (ℝ → X → ℝ)) :=
  {p | IsMemoryAdmissibleOn M psiF0 psiG0 T_hor p.1 p.2}

/-- Definitional unfolding of `memoryAdmissibleSetOn`. -/
theorem memoryAdmissibleSetOn_def (M psiF0 psiG0 : X → ℝ) (T_hor : ℝ) :
    memoryAdmissibleSetOn M psiF0 psiG0 T_hor =
      {p | IsMemoryAdmissibleOn M psiF0 psiG0 T_hor p.1 p.2} := by rfl

/-- Membership characterization for `memoryAdmissibleSetOn`. -/
@[simp, grind =]
theorem mem_memoryAdmissibleSetOn_iff (M psiF0 psiG0 : X → ℝ) (T_hor : ℝ)
    (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    p ∈ memoryAdmissibleSetOn M psiF0 psiG0 T_hor ↔
      IsMemoryAdmissibleOn M psiF0 psiG0 T_hor p.1 p.2 := Iff.rfl

/-- Global admissible function set $S$ on $[0, \infty)$ with spatially varying bound
$M : X \to \mathbb{R}$ and initial datum $(\psi^F_0, \psi^G_0)$ satisfying
$\psi^F(0, \mathbf{x}) + \psi^G(0, \mathbf{x}) = M(\mathbf{x})$. -/
structure IsMemoryAdmissible (M psiF0 psiG0 : X → ℝ) (psiF psiG : ℝ → X → ℝ) : Prop where
  /-- Time continuity of $\psi^F(\cdot, \mathbf{x})$ on $[0, \infty)$. -/
  continuousOn_F : ∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0)
  /-- Time continuity of $\psi^G(\cdot, \mathbf{x})$ on $[0, \infty)$. -/
  continuousOn_G : ∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0)
  /-- Spatial measurability of $\psi^F(t, \cdot)$ for every $t \ge 0$. -/
  measurable_F : ∀ t ≥ 0, Measurable (psiF t)
  /-- Spatial measurability of $\psi^G(t, \cdot)$ for every $t \ge 0$. -/
  measurable_G : ∀ t ≥ 0, Measurable (psiG t)
  /-- Monotone nonincreasingness of $\psi^G(\cdot, \mathbf{x})$ on $[0, \infty)$. -/
  antitoneOn_G : ∀ x, AntitoneOn (fun t ↦ psiG t x) (Ici 0)
  /-- Pointwise nonnegativity and upper bound $M(\mathbf{x})$ for $\psi^F$. -/
  bounds_F : ∀ t ≥ 0, ∀ x, 0 ≤ psiF t x ∧ psiF t x ≤ M x
  /-- Pointwise nonnegativity and upper bound $M(\mathbf{x})$ for $\psi^G$. -/
  bounds_G : ∀ t ≥ 0, ∀ x, 0 ≤ psiG t x ∧ psiG t x ≤ M x
  /-- Initial firing-tree density equals $\psi^F_0$. -/
  init_F : ∀ x, psiF 0 x = psiF0 x
  /-- Initial green-tree density equals $\psi^G_0$. -/
  init_G : ∀ x, psiG 0 x = psiG0 x
  /-- Initial total density equals $M(\mathbf{x})$. -/
  init_sum : ∀ x, psiF 0 x + psiG 0 x = M x

/-- Field-level unfolding of `IsMemoryAdmissible`. -/
@[simp, grind =]
theorem isMemoryAdmissible_iff (M psiF0 psiG0 : X → ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsMemoryAdmissible M psiF0 psiG0 psiF psiG ↔
      (∀ x, ContinuousOn (fun t ↦ psiF t x) (Ici 0)) ∧
      (∀ x, ContinuousOn (fun t ↦ psiG t x) (Ici 0)) ∧
      (∀ t ≥ 0, Measurable (psiF t)) ∧
      (∀ t ≥ 0, Measurable (psiG t)) ∧
      (∀ x, AntitoneOn (fun t ↦ psiG t x) (Ici 0)) ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ psiF t x ∧ psiF t x ≤ M x) ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ psiG t x ∧ psiG t x ≤ M x) ∧
      (∀ x, psiF 0 x = psiF0 x) ∧ (∀ x, psiG 0 x = psiG0 x) ∧
      (∀ x, psiF 0 x + psiG 0 x = M x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Global admissible function set $S$ as a set of pairs $(\psi^F, \psi^G)$. -/
def memoryAdmissibleSet (M psiF0 psiG0 : X → ℝ) : Set ((ℝ → X → ℝ) × (ℝ → X → ℝ)) :=
  {p | IsMemoryAdmissible M psiF0 psiG0 p.1 p.2}

/-- Definitional unfolding of `memoryAdmissibleSet`. -/
theorem memoryAdmissibleSet_def (M psiF0 psiG0 : X → ℝ) :
    memoryAdmissibleSet M psiF0 psiG0 =
      {p | IsMemoryAdmissible M psiF0 psiG0 p.1 p.2} := by rfl

/-- Membership characterization for `memoryAdmissibleSet`. -/
@[simp, grind =]
theorem mem_memoryAdmissibleSet_iff (M psiF0 psiG0 : X → ℝ) (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    p ∈ memoryAdmissibleSet M psiF0 psiG0 ↔ IsMemoryAdmissible M psiF0 psiG0 p.1 p.2 := Iff.rfl

/-- Any globally admissible pair $(\psi^F, \psi^G) \in S$ restricts to $S_{T_{\mathrm{hor}}}$. -/
theorem IsMemoryAdmissible.toOn {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ}
    (h : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) (T_hor : ℝ) :
    IsMemoryAdmissibleOn M psiF0 psiG0 T_hor psiF psiG :=
  ⟨fun x ↦ (h.1 x).mono Icc_subset_Ici_self, fun x ↦ (h.2 x).mono Icc_subset_Ici_self,
   fun t ht ↦ h.3 t ht.1, fun t ht ↦ h.4 t ht.1, fun x ↦ (h.5 x).mono Icc_subset_Ici_self,
   fun t ht x ↦ h.6 t ht.1 x, fun t ht x ↦ h.7 t ht.1 x, h.8, h.9, h.10⟩

/-- For any $(\psi^F, \psi^G) \in S_{T_{\mathrm{hor}}}$ and $t \in [0, T_{\mathrm{hor}}]$,
$\psi^G(t, \mathbf{x}) \le \psi^G(0, \mathbf{x})$. -/
theorem IsMemoryAdmissibleOn.psiG_le_zero {M psiF0 psiG0 : X → ℝ} {T_hor : ℝ}
    {psiF psiG : ℝ → X → ℝ} (h : IsMemoryAdmissibleOn M psiF0 psiG0 T_hor psiF psiG)
    {t : ℝ} (ht : t ∈ Icc 0 T_hor) (x : X) : psiG t x ≤ psiG 0 x :=
  h.antitoneOn_G x ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- For any $(\psi^F, \psi^G) \in S$ and $t \ge 0$,
$\psi^G(t, \mathbf{x}) \le \psi^G(0, \mathbf{x})$. -/
theorem IsMemoryAdmissible.psiG_le_zero {M psiF0 psiG0 : X → ℝ}
    {psiF psiG : ℝ → X → ℝ} (h : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : psiG t x ≤ psiG 0 x :=
  h.antitoneOn_G x self_mem_Ici ht ht

/-! #### Nonnegativity, bounds, and monotonicity of `fireSpreadingFlux` and $I(t, \mathbf{x})$ -/

/-- Nonnegativity of $a(t, \mathbf{x})$ when $\psi^G(t, \mathbf{x}) \ge 0$,
$W(t, \mathbf{x}, \mathbf{y}) \ge 0$, and $\psi^F(t, \mathbf{y}) \ge 0$. -/
theorem fireSpreadingFlux_nonneg {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hG : 0 ≤ psiG t x) (hW : ∀ y, 0 ≤ W t x y) (hF : ∀ y, 0 ≤ psiF t y) :
    0 ≤ fireSpreadingFlux μ psiG W psiF t x := by
  rw [fireSpreadingFlux_def]
  exact integral_nonneg fun y ↦ mul_nonneg (mul_nonneg hG (hW y)) (hF y)

/-- Pointwise upper bound $a(t, \mathbf{x}) \le
\psi^G(t, \mathbf{x})\,\overline{M}\,\mu(\mathrm{univ}).\mathrm{toReal}\,\overline{W}$ when
$0 \le \psi^G(t, \mathbf{x})$, $0 \le W \le \overline{W}$, and $0 \le \psi^F \le \overline{M}$. -/
theorem fireSpreadingFlux_le_mul {μ : Measure X} [IsFiniteMeasure μ] {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t M_bar W_bar : ℝ} {x : X}
    (hG : 0 ≤ psiG t x) (hW : ∀ y, 0 ≤ W t x y ∧ W t x y ≤ W_bar)
    (hF : ∀ y, 0 ≤ psiF t y ∧ psiF t y ≤ M_bar) :
    fireSpreadingFlux μ psiG W psiF t x ≤ psiG t x * (M_bar * (μ univ).toReal * W_bar) := by
  rw [fireSpreadingFlux_eq_mul_integral]
  refine mul_le_mul_of_nonneg_left ?_ hG
  have hbound : ∀ y, W t x y * psiF t y ≤ W_bar * M_bar := fun y ↦
    mul_le_mul (hW y).2 (hF y).2 (hF y).1 ((hW y).1.trans (hW y).2)
  have hle : ∫ y, W t x y * psiF t y ∂μ ≤ ∫ _ : X, (W_bar * M_bar) ∂μ := by
    by_cases hint : Integrable (fun y ↦ W t x y * psiF t y) μ
    · exact integral_mono hint (integrable_const _) hbound
    · rw [integral_undef hint, integral_const, smul_eq_mul]
      exact mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ((hW x).1.trans (hW x).2) ((hF x).1.trans (hF x).2))
  rw [integral_const, smul_eq_mul, Measure.real_def] at hle
  linarith

/-- Nonnegativity of `cumulativeIgnitedDensity` for $t \ge 0$ when $\psi^G, W, \psi^F \ge 0$. -/
theorem cumulativeIgnitedDensity_nonneg {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ} {x : X} (ht : 0 ≤ t)
    (hG : ∀ tau ∈ Icc 0 t, 0 ≤ psiG tau x) (hW : ∀ tau ∈ Icc 0 t, ∀ y, 0 ≤ W tau x y)
    (hF : ∀ tau ∈ Icc 0 t, ∀ y, 0 ≤ psiF tau y) :
    0 ≤ cumulativeIgnitedDensity μ psiG W psiF t x := by
  rw [cumulativeIgnitedDensity_def]
  exact intervalIntegral.integral_nonneg ht fun tau htau ↦
    fireSpreadingFlux_nonneg (hG tau htau) (hW tau htau) (hF tau htau)

private lemma monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (hint : ∀ t ≥ 0, IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
      volume 0 t) :
    MonotoneOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
  have hsub : uIcc t₁ t₂ ⊆ uIcc 0 t₂ := by
    rw [uIcc_of_le hle, uIcc_of_le ht₂]; exact Icc_subset_Icc ht₁ le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint t₁ ht₁)
    ((hint t₂ ht₂).mono_set hsub)]
  have hrem : 0 ≤ ∫ tau in t₁..t₂, fireSpreadingFlux μ psiG W psiF tau x :=
    intervalIntegral.integral_nonneg hle fun tau htau ↦ ha_nn tau (ht₁.trans htau.1)
  linarith

/-- For nonnegative $\psi^G, W, \psi^F$ such that $\tau \mapsto a(\tau, \mathbf{x})$ is locally
integrable on $[0, \infty)$, the cumulative ignited density
$t \mapsto \mathrm{cumulativeIgnitedDensity}\,\mu\,\psi^G\,W\,\psi^F\,t\,\mathbf{x}$ is
nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_cumulativeIgnitedDensity {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (hG : ∀ tau ≥ 0, 0 ≤ psiG tau x) (hW : ∀ tau ≥ 0, ∀ y, 0 ≤ W tau x y)
    (hF : ∀ tau ≥ 0, ∀ y, 0 ≤ psiF tau y)
    (hint : ∀ t ≥ 0, IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
      volume 0 t) :
    MonotoneOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0) :=
  monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg
    (fun tau htau ↦ fireSpreadingFlux_nonneg (hG tau htau) (hW tau htau) (hF tau htau)) hint

/-! #### Cutoff time $T(\mathbf{x})$, indicator $\eta$, and operators $R_G, R_F, \mathcal{T}$ -/

/-- Threshold time $T(\mathbf{x}) \in \mathbb{R}_{\ge 0}^\infty$ (`WithTop ℝ`) at which the
cumulative ignited density reaches $\psi^G(0, \mathbf{x})$ if such a time $t \ge 0$ exists, and
$\top$ ($\infty$) otherwise. -/
noncomputable def memoryCutoffTime (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (x : X) : WithTop ℝ :=
  @ite _ (∃ t ≥ 0, psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x)
    (Classical.propDecidable _)
    ↑(sInf {t : ℝ | 0 ≤ t ∧ psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x}) ⊤

/-- Definitional unfolding of `memoryCutoffTime`. -/
theorem memoryCutoffTime_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (x : X) :
    memoryCutoffTime μ psiG W psiF x =
      @ite _ (∃ t ≥ 0, psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x)
        (Classical.propDecidable _)
        ↑(sInf {t : ℝ | 0 ≤ t ∧ psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x})
        ⊤ := by rfl

/-- Cutoff indicator function $\eta(t, \mathbf{x}) \in \{0, 1\}$, equal to $1$ if
$t \le T(\mathbf{x})$ and $0$ otherwise. -/
noncomputable def memoryCutoffIndicator (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  @ite _ ((t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x)
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `memoryCutoffIndicator`. -/
theorem memoryCutoffIndicator_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryCutoffIndicator μ psiG W psiF t x =
      @ite _ ((t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Nonnegativity of the cutoff indicator $\eta(t, \mathbf{x})$. -/
theorem memoryCutoffIndicator_nonneg (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    0 ≤ memoryCutoffIndicator μ psiG W psiF t x := by
  rw [memoryCutoffIndicator_def]; split_ifs <;> norm_num

/-- Upper bound $\eta(t, \mathbf{x}) \le 1$ for the cutoff indicator. -/
theorem memoryCutoffIndicator_le_one (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryCutoffIndicator μ psiG W psiF t x ≤ 1 := by
  rw [memoryCutoffIndicator_def]; split_ifs <;> norm_num

/-- Absolute-value bound $|\eta(t, \mathbf{x})| \le 1$ for the cutoff indicator. -/
theorem abs_memoryCutoffIndicator_le_one (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    |memoryCutoffIndicator μ psiG W psiF t x| ≤ 1 := by
  rw [abs_of_nonneg (memoryCutoffIndicator_nonneg μ psiG W psiF t x)]
  exact memoryCutoffIndicator_le_one μ psiG W psiF t x

/-- For any fixed spatial position $\mathbf{x} \in X$, $\tau \mapsto \eta(\tau, \mathbf{x})$ is a
measurable function of time $\tau \in \mathbb{R}$. -/
theorem measurable_memoryCutoffIndicator_left (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (x : X) :
    Measurable fun tau ↦ memoryCutoffIndicator μ psiG W psiF tau x := by
  simp only [memoryCutoffIndicator_def]
  cases hT : memoryCutoffTime μ psiG W psiF x with
  | top => simp [measurable_const]
  | coe t0 =>
    simp_rw [WithTop.coe_le_coe]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Multiplying any interval-integrable function of time by `memoryCutoffIndicator` preserves
`IntervalIntegrable`. -/
theorem intervalIntegrable_mul_memoryCutoffIndicator {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (x : X) :
    IntervalIntegrable (fun tau ↦ f tau * memoryCutoffIndicator μ psiG W psiF tau x)
      volume a b := by
  have hmeas := measurable_memoryCutoffIndicator_left μ psiG W psiF x
  have hbdd : ∀ (s : Set ℝ), ∀ᵐ tau ∂volume.restrict s,
      ‖memoryCutoffIndicator μ psiG W psiF tau x‖ ≤ 1 :=
    fun _ ↦ Filter.Eventually.of_forall fun tau ↦ by
      rw [Real.norm_eq_abs]; exact abs_memoryCutoffIndicator_le_one μ psiG W psiF tau x
  have hcomm : (fun tau ↦ memoryCutoffIndicator μ psiG W psiF tau x * f tau) =
      fun tau ↦ f tau * memoryCutoffIndicator μ psiG W psiF tau x := by ext tau; ring
  rw [← hcomm]
  exact ⟨Integrable.bdd_mul hf.1 hmeas.aestronglyMeasurable (hbdd _),
    Integrable.bdd_mul hf.2 hmeas.aestronglyMeasurable (hbdd _)⟩

/-- Cutoff green-depletion operator
$R_G(\psi^F, \psi^G)(t, \mathbf{x}) =
\int_0^t a(\tau, \mathbf{x})\,\eta(\tau, \mathbf{x})\,d\tau$. -/
noncomputable def memoryOperatorRG (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in (0 : ℝ)..t,
    fireSpreadingFlux μ psiG W psiF tau x * memoryCutoffIndicator μ psiG W psiF tau x

/-- Definitional unfolding of `memoryOperatorRG`. -/
theorem memoryOperatorRG_def (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryOperatorRG μ W psiF psiG t x =
      ∫ tau in (0 : ℝ)..t,
        fireSpreadingFlux μ psiG W psiF tau x *
          memoryCutoffIndicator μ psiG W psiF tau x := by rfl

/-- Cutoff green-depletion operator vanishes at $t = 0$. -/
@[simp, grind =]
theorem memoryOperatorRG_zero (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (x : X) : memoryOperatorRG μ W psiF psiG 0 x = 0 := by
  simp [memoryOperatorRG_def]

/-- Cutoff surviving-ignition operator
$R_F(\psi^F, \psi^G)(t, \mathbf{x}) =
\int_0^t a(\tau, \mathbf{x})\,\pi(t - \tau)\,\eta(\tau, \mathbf{x})\,d\tau$. -/
noncomputable def memoryOperatorRF (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in (0 : ℝ)..t,
    fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) *
      memoryCutoffIndicator μ psiG W psiF tau x

/-- Definitional unfolding of `memoryOperatorRF`. -/
theorem memoryOperatorRF_def (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryOperatorRF μ W pi psiF psiG t x =
      ∫ tau in (0 : ℝ)..t,
        fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) *
          memoryCutoffIndicator μ psiG W psiF tau x := by rfl

/-- Cutoff surviving-ignition operator vanishes at $t = 0$. -/
@[simp, grind =]
theorem memoryOperatorRF_zero (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (x : X) : memoryOperatorRF μ W pi psiF psiG 0 x = 0 := by
  simp [memoryOperatorRF_def]

/-- Firing component $\widetilde{\psi}^F(t, \mathbf{x}) = \psi^F(0, \mathbf{x})\pi(t) +
R_F(\psi^F, \psi^G)(t, \mathbf{x})$ of $\mathcal{T}$. -/
noncomputable def memoryOperatorTF (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  psiF 0 x * pi t + memoryOperatorRF μ W pi psiF psiG t x

/-- Definitional unfolding of `memoryOperatorTF`. -/
theorem memoryOperatorTF_def (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryOperatorTF μ W pi psiF psiG t x =
      psiF 0 x * pi t + memoryOperatorRF μ W pi psiF psiG t x := by rfl

/-- Firing component of $\mathcal{T}$ evaluates to $\psi^F(0, \mathbf{x})\pi(0)$ at $t = 0$. -/
@[simp, grind =]
theorem memoryOperatorTF_zero (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (psiF psiG : ℝ → X → ℝ) (x : X) :
    memoryOperatorTF μ W pi psiF psiG 0 x = psiF 0 x * pi 0 := by simp [memoryOperatorTF_def]

/-- Green component $\widetilde{\psi}^G(t, \mathbf{x}) = \psi^G(0, \mathbf{x}) -
R_G(\psi^F, \psi^G)(t, \mathbf{x})$ of $\mathcal{T}$. -/
noncomputable def memoryOperatorTG (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  psiG 0 x - memoryOperatorRG μ W psiF psiG t x

/-- Definitional unfolding of `memoryOperatorTG`. -/
theorem memoryOperatorTG_def (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryOperatorTG μ W psiF psiG t x =
      psiG 0 x - memoryOperatorRG μ W psiF psiG t x := by rfl

/-- Green component of $\mathcal{T}$ evaluates to $\psi^G(0, \mathbf{x})$ at $t = 0$. -/
@[simp, grind =]
theorem memoryOperatorTG_zero (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (x : X) :
    memoryOperatorTG μ W psiF psiG 0 x = psiG 0 x := by simp [memoryOperatorTG_def]

/-- Coupled memory fixed-point operator
$\mathcal{T}(\psi^F, \psi^G) = (\widetilde{\psi}^F, \widetilde{\psi}^G)$. -/
noncomputable def memoryOperatorT (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) : (ℝ → X → ℝ) × (ℝ → X → ℝ) :=
  (memoryOperatorTF μ W pi p.1 p.2, memoryOperatorTG μ W p.1 p.2)

/-- Definitional unfolding of `memoryOperatorT`. -/
theorem memoryOperatorT_def (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    memoryOperatorT μ W pi p =
      (memoryOperatorTF μ W pi p.1 p.2, memoryOperatorTG μ W p.1 p.2) := by rfl

/-- First projection of `memoryOperatorT`. -/
@[simp, grind =]
theorem memoryOperatorT_fst (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memoryOperatorT μ W pi p).1 = memoryOperatorTF μ W pi p.1 p.2 := by rfl

/-- Second projection of `memoryOperatorT`. -/
@[simp, grind =]
theorem memoryOperatorT_snd (μ : Measure X) (W : ℝ → X → X → ℝ) (pi : ℝ → ℝ)
    (p : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memoryOperatorT μ W pi p).2 = memoryOperatorTG μ W p.1 p.2 := by rfl

/-! #### Exact characterization of $T(\mathbf{x})$, $R_G$, $R_F$, and fixed points -/

/-- Continuity of
$t \mapsto \mathrm{cumulativeIgnitedDensity}\,\mu\,\psi^G\,W\,\psi^F\,t\,\mathbf{x}$
on $[0, \infty)$ when $\tau \mapsto a(\tau, \mathbf{x})$ is locally interval-integrable on
$[0, \infty)$. -/
theorem continuousOn_cumulativeIgnitedDensity {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s) :
    ContinuousOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0) := by
  intro t ht
  have ht1 : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint := ha_int (t + 1) ht1
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le ht1] at hprim
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact ((hprim t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds).congr
    (fun s _ ↦ cumulativeIgnitedDensity_def μ psiG W psiF s x)
    (cumulativeIgnitedDensity_def μ psiG W psiF t x)

/-- When $0 \le \psi^G(0, \mathbf{x})$ and $t \mapsto I(t, \mathbf{x})$ is continuous on
$[0, \infty)$, if $T(\mathbf{x}) = \uparrow t_0$ is finite, then $t_0 \ge 0$,
$I(t_0, \mathbf{x}) = \psi^G(0, \mathbf{x})$, and $I(\tau, \mathbf{x}) < \psi^G(0, \mathbf{x})$
for every $\tau \in [0, t_0)$. -/
theorem memoryCutoffTime_eq_coe_spec {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X} {t0 : ℝ} (hG0 : 0 ≤ psiG 0 x)
    (hI_cont : ContinuousOn (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) (Ici 0))
    (hT : memoryCutoffTime μ psiG W psiF x = ↑t0) :
    0 ≤ t0 ∧ cumulativeIgnitedDensity μ psiG W psiF t0 x = psiG 0 x ∧
      ∀ tau ∈ Ico 0 t0, cumulativeIgnitedDensity μ psiG W psiF tau x < psiG 0 x := by
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x}
  rw [memoryCutoffTime_def] at hT
  split_ifs at hT with hex
  · have ht0_eq : sInf A = t0 := WithTop.coe_inj.mp hT
    rcases hex with ⟨t1, ht1_nn, ht1_le⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1⟩
    have hA_closed : IsClosed A := by
      have hsub : A = Ici 0 ∩
          (fun t ↦ cumulativeIgnitedDensity μ psiG W psiF t x) ⁻¹' Ici (psiG 0 x) := by
        ext t; simp [A]
      rw [hsub]; exact hI_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have ht0_mem : t0 ∈ A := ht0_eq ▸ hA_closed.csInf_mem ⟨t1, ht1_nn, ht1_le⟩ hA_bdd
    have hlt_before : ∀ tau ∈ Ico 0 t0,
        cumulativeIgnitedDensity μ psiG W psiF tau x < psiG 0 x := fun tau htau ↦ by
      by_contra hge; push Not at hge
      linarith [htau.2, ht0_eq ▸ csInf_le hA_bdd ⟨htau.1, hge⟩]
    have ht0_le : cumulativeIgnitedDensity μ psiG W psiF t0 x ≤ psiG 0 x := by
      have h0 : cumulativeIgnitedDensity μ psiG W psiF 0 x ≤ psiG 0 x := by simpa using hG0
      rcases intermediate_value_Icc ht0_mem.1 (hI_cont.mono Icc_subset_Ici_self)
        ⟨h0, ht0_mem.2⟩ with ⟨s, hs_mem, hs_eq⟩
      dsimp only at hs_eq
      have hs_eq_t0 : s = t0 :=
        le_antisymm hs_mem.2 (ht0_eq ▸ csInf_le hA_bdd ⟨hs_mem.1, hs_eq.ge⟩)
      rw [← hs_eq_t0, hs_eq]
    exact ⟨ht0_mem.1, le_antisymm ht0_le ht0_mem.2, hlt_before⟩
  · exact absurd hT WithTop.top_ne_coe

/-- If $T(\mathbf{x}) = \top$, then $I(t, \mathbf{x}) < \psi^G(0, \mathbf{x})$ for all
$t \ge 0$. -/
theorem cumulativeIgnitedDensity_lt_of_memoryCutoffTime_eq_top
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (hT : memoryCutoffTime μ psiG W psiF x = ⊤) {t : ℝ} (ht : 0 ≤ t) :
    cumulativeIgnitedDensity μ psiG W psiF t x < psiG 0 x := by
  rw [memoryCutoffTime_def] at hT
  split_ifs at hT with hex
  · exact absurd hT WithTop.coe_ne_top
  · push Not at hex; exact hex t ht

/-- Whenever $0 \le t$ and $(t : \mathrm{WithTop}\ \mathbb{R}) \le T(\mathbf{x})$,
$I(t, \mathbf{x}) \le \psi^G(0, \mathbf{x})$. -/
theorem cumulativeIgnitedDensity_le_of_le_memoryCutoffTime
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X} {t : ℝ}
    (hG0 : 0 ≤ psiG 0 x)
    (hI_cont : ContinuousOn (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x) (Ici 0))
    (ht : 0 ≤ t) (hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x) :
    cumulativeIgnitedDensity μ psiG W psiF t x ≤ psiG 0 x := by
  cases hT : memoryCutoffTime μ psiG W psiF x with
  | top => exact (cumulativeIgnitedDensity_lt_of_memoryCutoffTime_eq_top hT ht).le
  | coe t0 =>
    rw [hT, WithTop.coe_le_coe] at hle
    obtain ⟨_, ht0_eq, hlt⟩ := memoryCutoffTime_eq_coe_spec hG0 hI_cont hT
    rcases eq_or_lt_of_le hle with rfl | hlt_t0
    · exact ht0_eq.le
    · exact (hlt t ⟨ht, hlt_t0⟩).le

/-- Conversely, if $I(\cdot, \mathbf{x})$ is nondecreasing on $[0, \infty)$ and
$I(t, \mathbf{x}) < \psi^G(0, \mathbf{x})$ for some $t \ge 0$, then
$(t : \mathrm{WithTop}\ \mathbb{R}) \le T(\mathbf{x})$ and $\eta(t, \mathbf{x}) = 1$. -/
theorem le_memoryCutoffTime_of_cumulativeIgnitedDensity_lt
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X} {t : ℝ}
    (hI_mono : MonotoneOn (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x) (Ici 0))
    (ht : 0 ≤ t) (hlt : cumulativeIgnitedDensity μ psiG W psiF t x < psiG 0 x) :
    (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x ∧
      memoryCutoffIndicator μ psiG W psiF t x = 1 := by
  have hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x := by
    rw [memoryCutoffTime_def]
    split_ifs with hex
    · rw [WithTop.coe_le_coe]
      rcases hex with ⟨t1, ht1_nn, ht1_ge⟩
      refine le_csInf ⟨t1, ht1_nn, ht1_ge⟩ fun s hs ↦ ?_
      by_contra hgt; push Not at hgt
      linarith [hI_mono hs.1 ht hgt.le, hs.2]
    · exact le_top
  exact ⟨hle, by simp [memoryCutoffIndicator_def, hle]⟩

/-- When $0 \le t$ and $(t : \mathrm{WithTop}\ \mathbb{R}) \le T(\mathbf{x})$,
$\eta(\tau, \mathbf{x}) = 1$ for all $\tau \in [0, t]$, so $R_G$ and $R_F$ coincide with
`cumulativeIgnitedDensity` and `memorySurvivingIgnited`. -/
theorem memoryOperatorRG_RF_eq_of_le_memoryCutoffTime
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    (pi : ℝ → ℝ) {x : X} {t : ℝ}
    (ht : 0 ≤ t) (hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x) :
    memoryOperatorRG μ W psiF psiG t x = cumulativeIgnitedDensity μ psiG W psiF t x ∧
      memoryOperatorRF μ W pi psiF psiG t x =
        memorySurvivingIgnited μ psiG W psiF pi t x := by
  have heta : ∀ tau ∈ uIcc 0 t, memoryCutoffIndicator μ psiG W psiF tau x = 1 :=
    fun tau htau ↦ by
      rw [uIcc_of_le ht] at htau
      have htau_le : (tau : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x :=
        (WithTop.coe_le_coe.mpr htau.2).trans hle
      simp [memoryCutoffIndicator_def, htau_le]
  refine ⟨?_, ?_⟩
  · rw [memoryOperatorRG_def, cumulativeIgnitedDensity_def]
    exact intervalIntegral.integral_congr fun tau htau ↦ by rw [heta tau htau, mul_one]
  · rw [memoryOperatorRF_def, memorySurvivingIgnited_def]
    exact intervalIntegral.integral_congr fun tau htau ↦ by rw [heta tau htau, mul_one]

private lemma integral_mul_memoryCutoffIndicator_of_ge_cutoff
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {f : ℝ → ℝ} {x : X} {t0 t : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hf1 : IntervalIntegrable f volume 0 t0) (hf2 : IntervalIntegrable f volume t0 t)
    (hT : memoryCutoffTime μ psiG W psiF x = ↑t0) :
    (∫ tau in (0 : ℝ)..t, f tau * memoryCutoffIndicator μ psiG W psiF tau x) =
      ∫ tau in (0 : ℝ)..t0, f tau := by
  have hi1 := intervalIntegrable_mul_memoryCutoffIndicator hf1 μ psiG W psiF x
  have hi2 := intervalIntegrable_mul_memoryCutoffIndicator hf2 μ psiG W psiF x
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1 : (∫ tau in (0 : ℝ)..t0, f tau * memoryCutoffIndicator μ psiG W psiF tau x) =
      ∫ tau in (0 : ℝ)..t0, f tau := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    exact setIntegral_congr_fun measurableSet_Ioc fun tau htau ↦ by
      simp [memoryCutoffIndicator_def, hT, htau.2]
  have h2 : (∫ tau in t0..t, f tau * memoryCutoffIndicator μ psiG W psiF tau x) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    have hcongr : EqOn (fun tau ↦ f tau * memoryCutoffIndicator μ psiG W psiF tau x)
        (fun _ ↦ (0 : ℝ)) (Ioc t0 t) := fun tau htau ↦ by
      simp [memoryCutoffIndicator_def, hT, not_le.mpr htau.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
  rw [h1, h2, add_zero]

/-- If $T(\mathbf{x}) = \uparrow t_0$ is finite at $\mathbf{x}$, then for all $t \ge t_0$,
$R_G(\psi^F, \psi^G)(t, \mathbf{x}) = \psi^G(0, \mathbf{x})$ and
$\widetilde{\psi}^G(t, \mathbf{x}) = 0$ (and $R_F(\psi^F, \psi^G)(t, \mathbf{x}) =
\int_0^{t_0} a(\tau, \mathbf{x})\pi(t - \tau)\,d\tau$). -/
theorem memoryOperatorTG_eq_zero_of_ge_cutoff
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    (pi : ℝ → ℝ) {x : X} {t0 t : ℝ} (hG0 : 0 ≤ psiG 0 x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) (hT : memoryCutoffTime μ psiG W psiF x = ↑t0) (ht : t0 ≤ t) :
    memoryOperatorRG μ W psiF psiG t x = psiG 0 x ∧
      memoryOperatorTG μ W psiF psiG t x = 0 ∧
      memoryOperatorRF μ W pi psiF psiG t x =
        ∫ tau in (0 : ℝ)..t0, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by
  obtain ⟨ht0_nn, ht0_eq, _⟩ := memoryCutoffTime_eq_coe_spec hG0
    (continuousOn_cumulativeIgnitedDensity ha_int) hT
  have ha1 := ha_int t0 ht0_nn
  have ha2 := intervalIntegrable_of_nonneg_le ha_int ht0_nn ht
  have hRG : memoryOperatorRG μ W psiF psiG t x = psiG 0 x := by
    rw [memoryOperatorRG_def,
      integral_mul_memoryCutoffIndicator_of_ge_cutoff ht0_nn ht ha1 ha2 hT,
      ← cumulativeIgnitedDensity_def, ht0_eq]
  have hpi_cont_sub : Continuous (fun tau ↦ pi (t - tau)) :=
    hpi_cont.comp (continuous_const.sub continuous_id)
  have hapi1 := ha1.mul_continuousOn hpi_cont_sub.continuousOn
  have hapi2 := ha2.mul_continuousOn hpi_cont_sub.continuousOn
  have hRF : memoryOperatorRF μ W pi psiF psiG t x =
      ∫ tau in (0 : ℝ)..t0, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by
    rw [memoryOperatorRF_def,
      integral_mul_memoryCutoffIndicator_of_ge_cutoff ht0_nn ht hapi1 hapi2 hT]
  exact ⟨hRG, by rw [memoryOperatorTG_def, hRG, sub_self], hRF⟩

/-- Closed-form minimum identity for $R_G$: when $0 \le \psi^G(0, \mathbf{x})$ and
$\tau \mapsto a(\tau, \mathbf{x}) \ge 0$ is locally interval-integrable on $[0, \infty)$,
for every $t \ge 0$:
$R_G(\psi^F, \psi^G)(t, \mathbf{x}) =
\min(\mathrm{cumulativeIgnitedDensity}\,\mu\,\psi^G\,W\,\psi^F\,t\,\mathbf{x},
\psi^G(0, \mathbf{x}))$. -/
theorem memoryOperatorRG_eq_min {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X} {t : ℝ} (hG0 : 0 ≤ psiG 0 x)
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (ht : 0 ≤ t) :
    memoryOperatorRG μ W psiF psiG t x =
      min (cumulativeIgnitedDensity μ psiG W psiF t x) (psiG 0 x) := by
  have hI_cont := continuousOn_cumulativeIgnitedDensity ha_int
  by_cases hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x
  · rw [(memoryOperatorRG_RF_eq_of_le_memoryCutoffTime (fun _ ↦ 0) ht hle).1]
    exact (min_eq_left
      (cumulativeIgnitedDensity_le_of_le_memoryCutoffTime hG0 hI_cont ht hle)).symm
  · cases hT : memoryCutoffTime μ psiG W psiF x with
    | top => rw [hT] at hle; exact absurd le_top hle
    | coe t0 =>
      rw [hT, WithTop.coe_le_coe, not_le] at hle
      obtain ⟨ht0_nn, ht0_eq, _⟩ := memoryCutoffTime_eq_coe_spec hG0 hI_cont hT
      rw [(memoryOperatorTG_eq_zero_of_ge_cutoff (fun _ ↦ 0) hG0 ha_int
        continuous_const hT hle.le).1]
      have hI_mono := monotoneOn_cumulativeIgnitedDensity_of_flux_nonneg ha_nn ha_int
      have hge : psiG 0 x ≤ cumulativeIgnitedDensity μ psiG W psiF t x :=
        ht0_eq ▸ hI_mono ht0_nn ht hle.le
      exact (min_eq_right hge).symm

/-- Whenever $0 \le t$ and
$\mathrm{cumulativeIgnitedDensity}\,\mu\,\psi^G\,W\,\psi^F\,t\,\mathbf{x} \le
\psi^G(0, \mathbf{x})$ (with $\tau \mapsto a(\tau, \mathbf{x}) \ge 0$ locally
interval-integrable on $[0, \infty)$ and $\pi$ continuous), $R_G$ and $R_F$ coincide at
$(t, \mathbf{x})$ with `cumulativeIgnitedDensity` and `memorySurvivingIgnited`. -/
theorem memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {pi : ℝ → ℝ} {x : X} {t : ℝ} (hG0 : 0 ≤ psiG 0 x)
    (ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) (ht : 0 ≤ t)
    (hI_le : cumulativeIgnitedDensity μ psiG W psiF t x ≤ psiG 0 x) :
    memoryOperatorRG μ W psiF psiG t x = cumulativeIgnitedDensity μ psiG W psiF t x ∧
      memoryOperatorRF μ W pi psiF psiG t x =
        memorySurvivingIgnited μ psiG W psiF pi t x := by
  have hRG : memoryOperatorRG μ W psiF psiG t x = cumulativeIgnitedDensity μ psiG W psiF t x := by
    rw [memoryOperatorRG_eq_min hG0 ha_nn ha_int ht, min_eq_left hI_le]
  refine ⟨hRG, ?_⟩
  by_cases hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x
  · exact (memoryOperatorRG_RF_eq_of_le_memoryCutoffTime pi ht hle).2
  · cases hT : memoryCutoffTime μ psiG W psiF x with
    | top => rw [hT] at hle; exact absurd le_top hle
    | coe t0 =>
      rw [hT, WithTop.coe_le_coe, not_le] at hle
      obtain ⟨ht0_nn, ht0_eq, _⟩ := memoryCutoffTime_eq_coe_spec hG0
        (continuousOn_cumulativeIgnitedDensity ha_int) hT
      rw [(memoryOperatorTG_eq_zero_of_ge_cutoff pi hG0 ha_int hpi_cont hT hle.le).2.2,
        memorySurvivingIgnited_def]
      have ha1 := ha_int t0 ht0_nn
      have ha2 := intervalIntegrable_of_nonneg_le ha_int ht0_nn hle.le
      have hpi_cont_sub : Continuous (fun tau ↦ pi (t - tau)) :=
        hpi_cont.comp (continuous_const.sub continuous_id)
      have hapi1 := ha1.mul_continuousOn hpi_cont_sub.continuousOn
      have hapi2 := ha2.mul_continuousOn hpi_cont_sub.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hapi1 hapi2]
      have hint_zero : ∫ tau in t0..t, fireSpreadingFlux μ psiG W psiF tau x = 0 := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals ha1 ha2
        rw [← cumulativeIgnitedDensity_def, ← cumulativeIgnitedDensity_def, ht0_eq] at hsplit
        have hrem_nn : 0 ≤ ∫ tau in t0..t, fireSpreadingFlux μ psiG W psiF tau x :=
          intervalIntegral.integral_nonneg hle.le fun tau htau ↦ ha_nn tau (ht0_nn.trans htau.1)
        linarith
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        hpi_cont_sub.continuousOn (s := Icc t0 t)
      have hle_pos : (∫ tau in t0..t,
          |fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)|) ≤
          ∫ tau in t0..t, max C 0 * fireSpreadingFlux μ psiG W psiF tau x := by
        refine intervalIntegral.integral_mono_on hle.le hapi2.abs
          (ha2.const_mul (max C 0)) fun tau htau ↦ ?_
        rw [abs_mul, abs_of_nonneg (ha_nn tau (ht0_nn.trans htau.1)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _ ▸ hC tau htau).trans (le_max_left C 0))
          (ha_nn tau (ht0_nn.trans htau.1))
      rw [intervalIntegral.integral_const_mul, hint_zero, mul_zero] at hle_pos
      have hrem_pi :
          (∫ tau in t0..t, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)) = 0 :=
        abs_nonpos_iff.mp ((intervalIntegral.abs_integral_le_integral_abs hle.le).trans hle_pos)
      rw [hrem_pi, add_zero]

/-- For $(\psi^F, \psi^G) \in S$ (with $\tau \mapsto a(\tau, \mathbf{x})$ locally
interval-integrable and nonnegative and $\pi$ continuous), $(\psi^F, \psi^G)$ is a solution of
the memory integral system on $[0, \infty)$ if and only if it is a fixed point of $\mathcal{T}$
on $[0, \infty)$. -/
theorem isMemoryIntegralSolution_iff_isFixedPt_memoryOperatorT
    {μ : Measure X} {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ} {M psiF0 psiG0 : X → ℝ}
    {psiF psiG : ℝ → X → ℝ} (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG)
    (hW_nn : ∀ t ≥ 0, ∀ x y, 0 ≤ W t x y)
    (ha_int : ∀ x, ∀ s ≥ 0, IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 s)
    (hpi_cont : Continuous pi) :
    IsMemoryIntegralSolution μ W pi psiF0 psiG0 psiF psiG ↔
      ∀ t ≥ 0, ∀ x,
        memoryOperatorTF μ W pi psiF psiG t x = psiF t x ∧
          memoryOperatorTG μ W psiF psiG t x = psiG t x := by
  have ha_nn : ∀ x, ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x :=
    fun x tau htau ↦ fireSpreadingFlux_nonneg (hS.bounds_G tau htau x).1 (hW_nn tau htau x)
      (fun y ↦ (hS.bounds_F tau htau y).1)
  constructor
  · intro hSol t ht x
    have hI_le : cumulativeIgnitedDensity μ psiG W psiF t x ≤ psiG 0 x := by
      linarith [hSol.eq_G t ht x, (hS.bounds_G t ht x).1]
    obtain ⟨hRG, hRF⟩ := memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le
      (hS.bounds_G 0 le_rfl x).1 (ha_nn x) (ha_int x) hpi_cont ht hI_le
    exact ⟨by rw [memoryOperatorTF_def, hRF, ← hSol.eq_F t ht x],
      by rw [memoryOperatorTG_def, hRG, ← hSol.eq_G t ht x]⟩
  · intro hFix
    have hI_le_all : ∀ t ≥ 0, ∀ x, cumulativeIgnitedDensity μ psiG W psiF t x ≤ psiG 0 x := by
      intro t ht x
      by_cases hle : (t : WithTop ℝ) ≤ memoryCutoffTime μ psiG W psiF x
      · exact cumulativeIgnitedDensity_le_of_le_memoryCutoffTime
          (hS.bounds_G 0 le_rfl x).1 (continuousOn_cumulativeIgnitedDensity (ha_int x)) ht hle
      · cases hT : memoryCutoffTime μ psiG W psiF x with
        | top => rw [hT] at hle; exact absurd le_top hle
        | coe t0 =>
          rw [hT, WithTop.coe_le_coe, not_le] at hle
          obtain ⟨ht0_nn, ht0_eq, _⟩ := memoryCutoffTime_eq_coe_spec
            (hS.bounds_G 0 le_rfl x).1
            (continuousOn_cumulativeIgnitedDensity (ha_int x)) hT
          have hG_zero : ∀ tau ≥ t0, psiG tau x = 0 := fun tau htau ↦ by
            rw [← (hFix tau (ht0_nn.trans htau) x).2,
              (memoryOperatorTG_eq_zero_of_ge_cutoff pi (hS.bounds_G 0 le_rfl x).1
                (ha_int x) hpi_cont hT htau).2.1]
          have ha_zero : ∀ tau ∈ Icc t0 t, fireSpreadingFlux μ psiG W psiF tau x = 0 :=
            fun tau htau ↦ by
              rw [fireSpreadingFlux_eq_mul_integral, hG_zero tau htau.1, zero_mul]
          have ha1 := ha_int x t0 ht0_nn
          have ha2 := intervalIntegrable_of_nonneg_le (ha_int x) ht0_nn hle.le
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals ha1 ha2).symm
          rw [← cumulativeIgnitedDensity_def, ← cumulativeIgnitedDensity_def, ht0_eq] at hsplit
          have hrem0 : ∫ tau in t0..t, fireSpreadingFlux μ psiG W psiF tau x = 0 := by
            rw [intervalIntegral.integral_congr fun tau htau ↦
              ha_zero tau (by rwa [uIcc_of_le hle.le] at htau)]
            simp
          linarith
    refine ⟨hS.init_F, hS.init_G, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
    · obtain ⟨_, hRF⟩ := memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le
        (hS.bounds_G 0 le_rfl x).1 (ha_nn x) (ha_int x) hpi_cont ht (hI_le_all t ht x)
      rw [← (hFix t ht x).1, memoryOperatorTF_def, hRF]
    · obtain ⟨hRG, _⟩ := memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le
        (hS.bounds_G 0 le_rfl x).1 (ha_nn x) (ha_int x) hpi_cont ht (hI_le_all t ht x)
      rw [← (hFix t ht x).2, memoryOperatorTG_def, hRG]

/-! #### Short-time window estimate and reduction to the uncut Volterra operator -/

/-- Short-time cumulative ignition estimate for $(\psi^F, \psi^G) \in S$:
if $0 \le M(\mathbf{x}) \le \overline{M}$ and $0 \le W \le \overline{W}$, then for every
$\tau \in [0, \overline{t}]$,
$\mathrm{cumulativeIgnitedDensity}\,\mu\,\psi^G\,W\,\psi^F\,\tau\,\mathbf{x} \le
\psi^G(0, \mathbf{x})(\overline{M}\,\mu(\mathrm{univ}).\mathrm{toReal}\,
\overline{W}\,\overline{t})$. -/
theorem cumulativeIgnitedDensity_le_of_memoryAdmissible
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ}
    {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {M_bar W_bar t_bar tau : ℝ} {x : X}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) (hM_bar : ∀ y, M y ≤ M_bar)
    (hW : ∀ s ∈ Icc 0 t_bar, ∀ y, 0 ≤ W s x y ∧ W s x y ≤ W_bar)
    (ha_int : IntervalIntegrable (fun s ↦ fireSpreadingFlux μ psiG W psiF s x) volume 0 tau)
    (htau : tau ∈ Icc 0 t_bar) :
    cumulativeIgnitedDensity μ psiG W psiF tau x ≤
      psiG 0 x * (M_bar * (μ univ).toReal * W_bar * t_bar) := by
  have hM_nn : 0 ≤ M_bar :=
    ((hS.bounds_F 0 le_rfl x).1.trans (hS.bounds_F 0 le_rfl x).2).trans (hM_bar x)
  have hW_nn : 0 ≤ W_bar := (hW tau htau x).1.trans (hW tau htau x).2
  have hflux_le : ∀ s ∈ Icc 0 tau,
      fireSpreadingFlux μ psiG W psiF s x ≤
        psiG 0 x * (M_bar * (μ univ).toReal * W_bar) := fun s hs ↦ by
    have h1 := fireSpreadingFlux_le_mul (μ := μ) (hS.bounds_G s hs.1 x).1
      (hW s ⟨hs.1, hs.2.trans htau.2⟩)
      (fun y ↦ ⟨(hS.bounds_F s hs.1 y).1, (hS.bounds_F s hs.1 y).2.trans (hM_bar y)⟩)
    exact h1.trans (mul_le_mul_of_nonneg_right (hS.psiG_le_zero hs.1 x) (by positivity))
  rw [cumulativeIgnitedDensity_def]
  have hint_le :=
    intervalIntegral.integral_mono_on htau.1 ha_int intervalIntegrable_const hflux_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hG0_nn : 0 ≤ psiG 0 x := (hS.bounds_G 0 le_rfl x).1
  have hmul_tau : tau * (psiG 0 x * (M_bar * (μ univ).toReal * W_bar)) ≤
      t_bar * (psiG 0 x * (M_bar * (μ univ).toReal * W_bar)) :=
    mul_le_mul_of_nonneg_right htau.2 (by positivity)
  linarith

/-- On any short time window $[0, \overline{t}]$ with
$\overline{M}\,\mu(\mathrm{univ}).\mathrm{toReal}\,\overline{W}\,\overline{t} < 1$, for every
$(\psi^F, \psi^G) \in S$ and $\tau \in [0, \overline{t}]$:
$\psi^G(\tau, \mathbf{x})\,\eta(\tau, \mathbf{x}) = \psi^G(\tau, \mathbf{x})$. -/
theorem memoryCutoffIndicator_mul_psiG_eq
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ}
    {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {M_bar W_bar t_bar tau : ℝ} {x : X}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) (hM_bar : ∀ y, M y ≤ M_bar)
    (hW : ∀ s ≥ 0, ∀ y, 0 ≤ W s x y ∧ W s x y ≤ W_bar)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun u ↦ fireSpreadingFlux μ psiG W psiF u x) volume 0 s)
    (hshort : M_bar * (μ univ).toReal * W_bar * t_bar < 1) (htau : tau ∈ Icc 0 t_bar) :
    psiG tau x * memoryCutoffIndicator μ psiG W psiF tau x = psiG tau x := by
  rcases eq_or_lt_of_le (hS.bounds_G 0 le_rfl x).1 with hG0_zero | hG0_pos
  · have hG_tau_zero : psiG tau x = 0 :=
      le_antisymm ((hS.psiG_le_zero htau.1 x).trans hG0_zero.symm.le)
        (hS.bounds_G tau htau.1 x).1
    simp [hG_tau_zero]
  · have hI_le := cumulativeIgnitedDensity_le_of_memoryAdmissible hS hM_bar
      (fun s hs y ↦ hW s hs.1 y) (ha_int tau htau.1) htau
    have hI_lt : cumulativeIgnitedDensity μ psiG W psiF tau x < psiG 0 x :=
      lt_of_le_of_lt hI_le (mul_lt_of_lt_one_right hG0_pos hshort)
    have hI_mono := monotoneOn_cumulativeIgnitedDensity (fun s hs ↦ (hS.bounds_G s hs x).1)
      (fun s hs y ↦ (hW s hs y).1) (fun s hs y ↦ (hS.bounds_F s hs y).1) ha_int
    rw [(le_memoryCutoffTime_of_cumulativeIgnitedDensity_lt hI_mono htau.1 hI_lt).2, mul_one]

/-- On any short time window $[0, \overline{t}]$ with
$\overline{M}\,\mu(\mathrm{univ}).\mathrm{toReal}\,\overline{W}\,\overline{t} \le 1$, for every
$(\psi^F, \psi^G) \in S$ and $t \in [0, \overline{t}]$, $R_G$ and $R_F$ coincide with the uncut
integrals `cumulativeIgnitedDensity` and `memorySurvivingIgnited`, and $\mathcal{T}$ coincides
with the uncut memory integral operator. -/
theorem memoryOperatorT_eq_uncut_of_short_time
    {μ : Measure X} [IsFiniteMeasure μ] {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ}
    {M psiF0 psiG0 : X → ℝ} {psiF psiG : ℝ → X → ℝ} {M_bar W_bar t_bar t : ℝ} {x : X}
    (hS : IsMemoryAdmissible M psiF0 psiG0 psiF psiG) (hM_bar : ∀ y, M y ≤ M_bar)
    (hW : ∀ s ≥ 0, ∀ y, 0 ≤ W s x y ∧ W s x y ≤ W_bar)
    (ha_int : ∀ s ≥ 0, IntervalIntegrable
      (fun u ↦ fireSpreadingFlux μ psiG W psiF u x) volume 0 s)
    (hpi_cont : Continuous pi) (hshort : M_bar * (μ univ).toReal * W_bar * t_bar ≤ 1)
    (ht : t ∈ Icc 0 t_bar) :
    memoryOperatorRG μ W psiF psiG t x = cumulativeIgnitedDensity μ psiG W psiF t x ∧
      memoryOperatorRF μ W pi psiF psiG t x =
        memorySurvivingIgnited μ psiG W psiF pi t x ∧
      memoryOperatorTF μ W pi psiF psiG t x =
        psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x ∧
      memoryOperatorTG μ W psiF psiG t x =
        psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x := by
  have hI_le1 := cumulativeIgnitedDensity_le_of_memoryAdmissible hS hM_bar
    (fun s hs y ↦ hW s hs.1 y) (ha_int t ht.1) ht
  have hI_le : cumulativeIgnitedDensity μ psiG W psiF t x ≤ psiG 0 x :=
    hI_le1.trans (mul_le_of_le_one_right (hS.bounds_G 0 le_rfl x).1 hshort)
  have ha_nn : ∀ tau ≥ 0, 0 ≤ fireSpreadingFlux μ psiG W psiF tau x :=
    fun tau htau ↦ fireSpreadingFlux_nonneg (hS.bounds_G tau htau x).1
      (fun y ↦ (hW tau htau y).1) (fun y ↦ (hS.bounds_F tau htau y).1)
  obtain ⟨hRG, hRF⟩ := memoryOperatorRG_RF_eq_of_cumulativeIgnitedDensity_le
    (hS.bounds_G 0 le_rfl x).1 ha_nn ha_int hpi_cont ht.1 hI_le
  exact ⟨hRG, hRF, by rw [memoryOperatorTF_def, hRF], by rw [memoryOperatorTG_def, hRG]⟩

end MemorySystemAndCutoff

end Papers.arxiv_2309_00660

end
