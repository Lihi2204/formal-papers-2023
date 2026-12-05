module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import PaperLib.Geometry.Euclidean.ConeProperty
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Support

/-!
# Standardness, Shape Constraints, Estimators, and Non-Decidability Functionals

Core definitions and foundational API for Cholaquidis, Moreno, and Pateiro-López, *On standardness:
estimation of the standardness constant and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- Shape restrictions: outside $r$-rolling (`IsOutsideRolling`), inside $r$-rolling
  (`IsInsideRolling`, `IsInsideBallRolling`), and $\rho$-cone-convexity (`IsConeConvex`).
- Standardness: Euclidean unit-ball volume `unitBallVol`, standardness (`IsStandardWith`),
  standardness constant (`standardnessConstant`), condition `(H1)` (`SatisfiesH1`), and
  boundary-gap function (`discrepancyOmega`).
- Set and standardness estimators: Devroye–Wise set estimator `devroyeWiseEstimator`, empirical
  ball density `plugInBallDensity`, plug-in standardness estimator `plugInStandardness`,
  bias-corrected index set `biasCorrectedIndexSet`, and bias-corrected estimator
  `biasCorrectedStandardness`.
- Non-decidability functionals and consistency: `absContFunctional`, `regularClosedFunctional`,
  `standardnessFunctional`, `IsConsistentlyEstimableOn`, and `IsASConsistentlyEstimableOn`.

## Main declarations

- `Papers.arxiv_2306_16295.IsOutsideRolling`, `Papers.arxiv_2306_16295.IsInsideRolling`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling`, `Papers.arxiv_2306_16295.IsConeConvex`.
- `Papers.arxiv_2306_16295.unitBallVol`, `Papers.arxiv_2306_16295.IsStandardWith`,
  `Papers.arxiv_2306_16295.standardnessConstant`, `Papers.arxiv_2306_16295.ballRatioInf`,
  `Papers.arxiv_2306_16295.SatisfiesH1`, `Papers.arxiv_2306_16295.discrepancyOmega`.
- `Papers.arxiv_2306_16295.devroyeWiseEstimator`, `Papers.arxiv_2306_16295.plugInBallDensity`,
  `Papers.arxiv_2306_16295.plugInStandardness`, `Papers.arxiv_2306_16295.biasCorrectedRadius`,
  `Papers.arxiv_2306_16295.biasCorrectedIndexSet`,
  `Papers.arxiv_2306_16295.biasCorrectedStandardness`.
- `Papers.arxiv_2306_16295.absContFunctional`,
  `Papers.arxiv_2306_16295.regularClosedFunctional`,
  `Papers.arxiv_2306_16295.standardnessFunctional`,
  `Papers.arxiv_2306_16295.IsConsistentlyEstimableOn`,
  `Papers.arxiv_2306_16295.IsASConsistentlyEstimableOn`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 2.1–2.2 (`def-outroll`, `def-stand`, lines 192–257): `IsOutsideRolling`,
  `IsInsideRolling`, `IsInsideBallRolling`, `IsConeConvex`, `unitBallVol`, `IsStandardWith`.
- Section 2.3 (`devwise`, line 264): `devroyeWiseEstimator`.
- Section 3 (`def:cte`, `H1`, lines 285–301): `standardnessConstant`, `ballRatioInf`,
  `SatisfiesH1`.
- Section 4 (`hatest0`, `th:esti`, `biascorrect`, lines 361–428): `discrepancyOmega`,
  `plugInBallDensity`, `plugInStandardness`, `biasCorrectedRadius`, `biasCorrectedIndexSet`,
  `biasCorrectedStandardness`.
- Section 6 (`densi`, `clausint`, `st`, lines 547–573): `absContFunctional`,
  `regularClosedFunctional`, `standardnessFunctional`, `IsConsistentlyEstimableOn`,
  `IsASConsistentlyEstimableOn`.

## Formalization Notes

None in definitions (note that defining inside $r$-rolling literally via `\overline{S^c}` misses
components of $S \setminus \overline{\mathrm{int}(S)}$; both `IsInsideRolling` and
`IsInsideBallRolling` are recorded here for faithful comparison and repair in `Standardness.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Shape Constraints in Euclidean Space -/

section ShapeConstraints

variable {d : ℕ}

/-- A closed set $S \subseteq \mathbb{R}^d$ satisfies the **(outside) $r$-rolling condition**
($r > 0$) if for every $s \in \partial S$, there exists $x \in S^c$ such that
$\overline{B}(x, r) \cap \partial S = \{s\}$. -/
def IsOutsideRolling (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Prop :=
  0 < r ∧ IsClosed S ∧ ∀ s ∈ frontier S, ∃ x ∈ Sᶜ, Metric.closedBall x r ∩ frontier S = {s}

/-- Definitional unfolding of `IsOutsideRolling`. -/
theorem isOutsideRolling_def (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    IsOutsideRolling S r = (0 < r ∧ IsClosed S ∧
      ∀ s ∈ frontier S, ∃ x ∈ Sᶜ, Metric.closedBall x r ∩ frontier S = {s}) := rfl

/-- Characterization of `IsOutsideRolling`. -/
@[simp, grind =]
theorem isOutsideRolling_iff {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    IsOutsideRolling S r ↔ 0 < r ∧ IsClosed S ∧
      ∀ s ∈ frontier S, ∃ x ∈ Sᶜ, Metric.closedBall x r ∩ frontier S = {s} := Iff.rfl

/-- A set $S \subseteq \mathbb{R}^d$ satisfies the literal **inside $r$-rolling condition** if
$\overline{S^c}$ satisfies `IsOutsideRolling` with radius $r$. -/
def IsInsideRolling (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Prop :=
  IsOutsideRolling (closure Sᶜ) r

/-- Definitional unfolding of `IsInsideRolling`. -/
theorem isInsideRolling_def (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    IsInsideRolling S r = IsOutsideRolling (closure Sᶜ) r := rfl

/-- Characterization of `IsInsideRolling`. -/
@[simp, grind =]
theorem isInsideRolling_iff {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    IsInsideRolling S r ↔ IsOutsideRolling (closure Sᶜ) r := Iff.rfl

/-- Standard interior rolling-ball condition: $S$ is closed, $r > 0$, and every boundary point
$s \in \partial S$ lies in a closed ball $\overline{B}(x, r) \subseteq S$. -/
def IsInsideBallRolling (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Prop :=
  0 < r ∧ IsClosed S ∧ ∀ s ∈ frontier S, ∃ x ∈ S, s ∈ Metric.closedBall x r ∧
    Metric.closedBall x r ⊆ S

/-- Definitional unfolding of `IsInsideBallRolling`. -/
theorem isInsideBallRolling_def (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    IsInsideBallRolling S r = (0 < r ∧ IsClosed S ∧
      ∀ s ∈ frontier S, ∃ x ∈ S, s ∈ Metric.closedBall x r ∧ Metric.closedBall x r ⊆ S) := rfl

/-- Characterization of `IsInsideBallRolling`. -/
@[simp, grind =]
theorem isInsideBallRolling_iff {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    IsInsideBallRolling S r ↔ 0 < r ∧ IsClosed S ∧
      ∀ s ∈ frontier S, ∃ x ∈ S, s ∈ Metric.closedBall x r ∧
        Metric.closedBall x r ⊆ S := Iff.rfl

/-- A set $S \subseteq \mathbb{R}^d$ fulfills the **$\rho$-cone-convex property**
($\rho \in (0, \pi]$) if every boundary point $x \in \partial S$ is the vertex of an open finite
cone of opening angle $\rho$ (half-angle $\rho / 2$) disjoint from $S$. -/
def IsConeConvex (S : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : Prop :=
  ρ ∈ Set.Ioc 0 Real.pi ∧ ∀ x ∈ frontier S, ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
    ∃ ε > 0, Disjoint (puncturedTruncatedCone x u (ρ / 2) ε) S

/-- Definitional unfolding of `IsConeConvex`. -/
theorem isConeConvex_def (S : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    IsConeConvex S ρ = (ρ ∈ Set.Ioc 0 Real.pi ∧ ∀ x ∈ frontier S,
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∃ ε > 0,
        Disjoint (puncturedTruncatedCone x u (ρ / 2) ε) S) := rfl

/-- Characterization of `IsConeConvex`. -/
@[simp, grind =]
theorem isConeConvex_iff {S : Set (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} :
    IsConeConvex S ρ ↔ ρ ∈ Set.Ioc 0 Real.pi ∧ ∀ x ∈ frontier S,
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∃ ε > 0,
        Disjoint (puncturedTruncatedCone x u (ρ / 2) ε) S := Iff.rfl

end ShapeConstraints

/-! ### 2. Standardness, Standardness Constant, and Condition (H1) -/

section StandardnessDefs

variable {d : ℕ}

/-- The $d$-dimensional Lebesgue volume $\omega_d = \mu(\overline{B}(0, 1))$ of the unit ball in
$\mathbb{R}^d$. -/
def unitBallVol (d : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional unfolding of `MeasureTheory.unitBallVol`. -/
theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := rfl

/-- Strict positivity of `unitBallVol d` for all $d \in \mathbb{N}$. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [unitBallVol_def, measureReal_def]
  have hlt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_closedBall_lt_top
  have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Volume of a closed ball of radius $r \ge 0$ in `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`). -/
theorem volume_real_closedBall_euclidean [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ d * unitBallVol d := by
  have : Nonempty (Fin d) := ⟨0⟩
  rw [unitBallVol_def, measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall,
    EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

/-- Volume of a closed ball of radius $r \ge 0$ in `ℝ≥0∞` (`d ≠ 0`). -/
theorem volume_closedBall_euclidean [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ d * unitBallVol d) := by
  rw [← volume_real_closedBall_euclidean x hr, ofReal_measureReal
    (measure_closedBall_lt_top (μ := volume) (x := x) (r := r)).ne]

/-- A Borel set $S \subseteq \mathbb{R}^d$ is **standard with respect to** a Borel measure $\nu$ if
there exist $\lambda > 0$ and $\delta > 0$ such that
$\nu(\overline{B}(x, \varepsilon) \cap S) \ge \delta \mu(\overline{B}(x, \varepsilon))$ for all
$x \in S$ and $0 < \varepsilon \le \lambda$. -/
def IsStandardWith (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet S ∧ ∃ lam > 0, ∃ δ > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
    ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)

/-- Definitional unfolding of `MeasureTheory.IsStandardWith`. -/
theorem isStandardWith_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsStandardWith S ν = (MeasurableSet S ∧ ∃ lam > 0, ∃ δ > 0,
      ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤
          ν (Metric.closedBall x ε ∩ S)) := rfl

/-- Characterization of `MeasureTheory.IsStandardWith`. -/
@[simp, grind =]
theorem isStandardWith_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    IsStandardWith S ν ↔ MeasurableSet S ∧ ∃ lam > 0, ∃ δ > 0,
      ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S) :=
  Iff.rfl

/-- Real-valued characterization of `IsStandardWith` for a finite measure `ν` (`d ≠ 0`). -/
theorem isStandardWith_iff_measureReal [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] :
    IsStandardWith S ν ↔ MeasurableSet S ∧ ∃ lam > 0, ∃ δ > 0,
      ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        δ * (ε ^ d * unitBallVol d) ≤ ν.real (Metric.closedBall x ε ∩ S) := by
  refine and_congr_right fun _ ↦
    exists_congr fun lam ↦ and_congr_right fun _ ↦
    exists_congr fun δ ↦ and_congr_right fun hδ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun ε hε ↦ forall_congr' fun _ ↦ ?_
  rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul hδ.le,
    ← ofReal_measureReal (measure_ne_top ν _), ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The **standardness constant** $\Upsilon(S, \nu)$ is the supremum of all $\delta > 0$ for which
there exists $\lambda > 0$ satisfying the standardness inequality on $S$. Returns $0$ if the set
of admissible $\delta$ is empty or unbounded above. -/
def standardnessConstant (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
    ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)}

/-- Definitional unfolding of `MeasureTheory.standardnessConstant`. -/
theorem standardnessConstant_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    standardnessConstant S ν =
      sSup {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)} := rfl

/-- The standardness constant is always nonnegative. -/
theorem standardnessConstant_nonneg (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ standardnessConstant S ν :=
  Real.sSup_nonneg fun _ h ↦ h.1.le

/-- Any non-standard pair `(S, ν)` with `MeasurableSet S` has `standardnessConstant S ν = 0`. -/
theorem standardnessConstant_eq_zero_of_not_isStandardWith
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hnot : ¬ IsStandardWith S ν) :
    standardnessConstant S ν = 0 := by
  have hemp : {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
      ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)} = ∅ := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hδ, lam, hlam, h⟩
    exact hnot ⟨hS, lam, hlam, δ, hδ, h⟩
  simp [standardnessConstant_def, hemp]

/-- If at some point $x_0 \in S$ the normalized ball ratios do not diverge along all small radii
(e.g. when `(H1)` holds or `ν ≪ volume` with locally bounded density), the set of admissible
standardness parameters is bounded above. -/
theorem bddAbove_standardnessParams_of_exists [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hb : ∃ x₀ ∈ S, ∃ M : ℝ, ∀ lam > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ lam ∧
      ν.real (Metric.closedBall x₀ ε ∩ S) ≤ M * (ε ^ d * unitBallVol d)) :
    BddAbove {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
      ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)} := by
  obtain ⟨x₀, hx₀, M, hM⟩ := hb
  refine ⟨max M 0, fun δ ⟨hδ, lam, hlam, h⟩ ↦ ?_⟩
  obtain ⟨ε, hε_pos, hε_lam, hε_M⟩ := hM lam hlam
  have h1 := h x₀ hx₀ ε hε_pos hε_lam
  rw [volume_closedBall_euclidean x₀ hε_pos.le, ← ENNReal.ofReal_mul hδ.le] at h1
  have hvol : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε_pos d) (unitBallVol_pos d)
  have h2 : δ * (ε ^ d * unitBallVol d) ≤ ν.real (Metric.closedBall x₀ ε ∩ S) := by
    have hle := ENNReal.toReal_mono (measure_ne_top ν _) h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hδ.le hvol.le), ← measureReal_def] at hle
  have hδM : δ * (ε ^ d * unitBallVol d) ≤ M * (ε ^ d * unitBallVol d) := h2.trans hε_M
  exact (le_of_mul_le_mul_right hδM hvol).trans (le_max_left M 0)

/-- Infimum of the normalized ball mass $\inf_{x \in S} \nu(\overline{B}(x, r)) /
(r^d \omega_d)$. -/
def ballRatioInf (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  sInf ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S)

/-- Definitional unfolding of `MeasureTheory.ballRatioInf`. -/
theorem ballRatioInf_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    ballRatioInf S ν r =
      sInf ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) := rfl

/-- Condition `(H1)`: the limit $\delta_{\mathrm{est}} = \lim_{r \to 0^+}
\inf_{x \in \mathrm{supp}(\nu)} \frac{\nu(\overline{B}(x, r))}{r^d \omega_d}$ exists and lies in
$(0, \infty)$. -/
def SatisfiesH1 (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ δ > 0, Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 δ)

/-- Definitional unfolding of `MeasureTheory.SatisfiesH1`. -/
theorem satisfiesH1_def (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    SatisfiesH1 ν = ∃ δ > 0, Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 δ) := rfl

/-- Characterization of `MeasureTheory.SatisfiesH1`. -/
@[simp, grind =]
theorem satisfiesH1_iff {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    SatisfiesH1 ν ↔ ∃ δ > 0, Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 δ) := Iff.rfl

/-- Bias discrepancy $\Omega(r) = \left| \inf_{x \in S} \frac{\nu(\overline{B}(x, r) \cap S)}
{\mu(\overline{B}(x, r))} - \Upsilon(S, \nu) \right|$. -/
def discrepancyOmega (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  |sInf ((fun x ↦ ν.real (Metric.closedBall x r ∩ S) / volume.real (Metric.closedBall x r)) '' S) -
    standardnessConstant S ν|

/-- Definitional unfolding of `MeasureTheory.discrepancyOmega`. -/
theorem discrepancyOmega_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    discrepancyOmega S ν r =
      |sInf ((fun x ↦ ν.real (Metric.closedBall x r ∩ S) /
        volume.real (Metric.closedBall x r)) '' S) - standardnessConstant S ν| := rfl

end StandardnessDefs

/-! ### 3. Estimators and Non-Decidability Functionals -/

section Estimators

variable {d : ℕ}

/-- The Devroye–Wise set estimator $\hat{S}_n = \bigcup_{i=1}^n \overline{B}(X_i, \varepsilon)$
for a finite sample $X : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
def devroyeWiseEstimator {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i : Fin n, Metric.closedBall (X i) ε

/-- Definitional unfolding of `devroyeWiseEstimator`. -/
theorem devroyeWiseEstimator_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    devroyeWiseEstimator X ε = ⋃ i : Fin n, Metric.closedBall (X i) ε := rfl

/-- Membership characterization for `devroyeWiseEstimator`. -/
@[simp, grind =]
theorem mem_devroyeWiseEstimator_iff {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ devroyeWiseEstimator X ε ↔ ∃ i : Fin n, y ∈ Metric.closedBall (X i) ε := by
  simp [devroyeWiseEstimator_def]

/-- Empirical normalized ball mass $\frac{\#(\aleph_n \cap \overline{B}(x, r))}{n r^d \omega_d}$
for a sample $X : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
def plugInBallDensity {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure X : Measure _).real (Metric.closedBall x r) /
    (r ^ d * unitBallVol d)

/-- Definitional unfolding of `plugInBallDensity`. -/
theorem plugInBallDensity_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    plugInBallDensity X r x =
      (TauCeti.Probability.empiricalFiniteMeasure X : Measure _).real (Metric.closedBall x r) /
        (r ^ d * unitBallVol d) := rfl

/-- Explicit sample-count formula for `plugInBallDensity`. -/
theorem plugInBallDensity_eq_card_div {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    plugInBallDensity X r x =
      let _ := Classical.propDecidable
      ((Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r).card : ℝ) /
        (n * (r ^ d * unitBallVol d)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [plugInBallDensity_def]
  · rw [plugInBallDensity_def, measureReal_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply Metric.isClosed_closedBall.measurableSet]
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum : (∑ i : Fin n,
        (Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X i)).toReal =
        ((Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r).card : ℝ) := by
      have hterm : ∀ i : Fin n,
          ((Metric.closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (X i)).toReal = if X i ∈ Metric.closedBall x r then (1 : ℝ) else 0 := fun i ↦ by
        by_cases hi : X i ∈ Metric.closedBall x r <;> simp [hi]
      rw [ENNReal.toReal_sum fun i _ ↦ by
        by_cases hi : X i ∈ Metric.closedBall x r <;> simp [hi]]
      simp_rw [hterm, Finset.sum_boole]
    rw [hsum, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    ring

/-- The plug-in estimator $\hat{\Upsilon}_n = \min_{1 \le j \le n} \frac{\#(\aleph_n \cap
\overline{B}(X_j, r_n)) / n}{r_n^d \omega_d}$ of the standardness constant (`0` when $n = 0$). -/
def plugInStandardness {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' h fun j : Fin n ↦ plugInBallDensity X r (X j)
  else 0

/-- Definitional unfolding of `plugInStandardness`. -/
theorem plugInStandardness_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    plugInStandardness X r =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.inf' h fun j : Fin n ↦ plugInBallDensity X r (X j)
      else 0 := rfl

/-- Characterization of `plugInStandardness` for nonempty sample index sets (`0 < n`). -/
@[simp]
theorem plugInStandardness_of_pos {n : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    plugInStandardness X r =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun j : Fin n ↦ plugInBallDensity X r (X j) := by
  rw [plugInStandardness_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h

/-- For $n \ge 1$, `plugInStandardness X r` is bounded above by `plugInBallDensity X r (X j)` for
every sample point $X_j$. -/
theorem plugInStandardness_le {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) (j : Fin n) :
    plugInStandardness X r ≤ plugInBallDensity X r (X j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [plugInStandardness_def]
  split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- Measurability of `plugInBallDensity (fun i ↦ X i) r (X j)` in the sample tuple. -/
theorem measurable_plugInBallDensity {n : ℕ} (r : ℝ) (j : Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ plugInBallDensity X r (X j)) := by
  classical
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ plugInBallDensity X r (X j)) =
      fun X ↦ (∑ i : Fin n, if dist (X i) (X j) ≤ r then (1 : ℝ) else 0) /
        (n * (r ^ d * unitBallVol d)) := by
    ext X
    rw [plugInBallDensity_eq_card_div]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Metric.mem_closedBall]
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  exact Measurable.ite (measurableSet_le (Measurable.dist (measurable_pi_apply i)
    (measurable_pi_apply j)) measurable_const) measurable_const measurable_const

private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun ω ↦ (insert a t).inf' hs fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (t.inf' ht fun i ↦ f i ω) := by
        ext ω; exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Borel measurability of `plugInStandardness (d := d) · r` on sample tuples. -/
theorem measurable_plugInStandardness {n : ℕ} (r : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ plugInStandardness X r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [plugInStandardness_def, measurable_const]
  · simp_rw [plugInStandardness_of_pos hn]
    exact measurable_finset_inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun j _ ↦ measurable_plugInBallDensity r j

/-- Bias-correction radius $r_n = (\log(n) / n)^{1 / (2d)}$ ($0$ when $n = 0$ or $d = 0$). -/
def biasCorrectedRadius (d n : ℕ) : ℝ :=
  if d = 0 then 0 else (Real.log n / n) ^ (1 / (2 * (d : ℝ)))

/-- Definitional unfolding of `biasCorrectedRadius`. -/
theorem biasCorrectedRadius_def (d n : ℕ) :
    biasCorrectedRadius d n = if d = 0 then 0 else (Real.log n / n) ^ (1 / (2 * (d : ℝ))) := rfl

/-- Positivity of `biasCorrectedRadius d n` for `d ≥ 1` and `n ≥ 2`. -/
theorem biasCorrectedRadius_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    0 < biasCorrectedRadius d n := by
  have hd0 : d ≠ 0 := by omega
  rw [biasCorrectedRadius_def]
  split_ifs with h
  · exact absurd h hd0
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    exact Real.rpow_pos_of_pos (div_pos (Real.log_pos hn1) (by positivity)) _

/-- Index set $\mathcal{A}_n$ of sample points whose empirical ball density is within factor
$1 + \omega_d r^{d/2}$ of $\hat{\Upsilon}_n$. -/
def biasCorrectedIndexSet {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (Fin n) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦
    plugInBallDensity X r (X i) ≤
      plugInStandardness X r * (1 + unitBallVol d * r ^ ((d : ℝ) / 2))

/-- Definitional unfolding of `biasCorrectedIndexSet`. -/
theorem biasCorrectedIndexSet_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    let _ := Classical.propDecidable
    biasCorrectedIndexSet X r = Finset.univ.filter fun i ↦
      plugInBallDensity X r (X i) ≤
        plugInStandardness X r * (1 + unitBallVol d * r ^ ((d : ℝ) / 2)) := rfl

/-- Membership characterization for `biasCorrectedIndexSet`. -/
@[simp, grind =]
theorem mem_biasCorrectedIndexSet_iff {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {i : Fin n} :
    i ∈ biasCorrectedIndexSet X r ↔
      plugInBallDensity X r (X i) ≤
        plugInStandardness X r * (1 + unitBallVol d * r ^ ((d : ℝ) / 2)) := by
  let _ := Classical.propDecidable
  rw [biasCorrectedIndexSet_def, Finset.mem_filter]
  simp

/-- The bias-corrected standardness estimator $\tilde{\Upsilon}_n = \hat{\Upsilon}_n \cdot
(1 + \#\mathcal{A}_n / n)$. -/
def biasCorrectedStandardness {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  plugInStandardness X r * (1 + ((biasCorrectedIndexSet X r).card : ℝ) / n)

/-- Definitional unfolding of `biasCorrectedStandardness`. -/
theorem biasCorrectedStandardness_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    biasCorrectedStandardness X r =
      plugInStandardness X r * (1 + ((biasCorrectedIndexSet X r).card : ℝ) / n) := rfl

/-- Indicator functional $\alpha(\nu) = \mathbf{1}\{\nu \ll \mu\}$ on Borel probability measures
over $\mathbb{R}^d$. -/
def absContFunctional (d : ℕ) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let _ := Classical.propDecidable
  if (ν : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume then 1 else 0

/-- Definitional unfolding of `absContFunctional`. -/
theorem absContFunctional_def (d : ℕ) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    let _ := Classical.propDecidable
    absContFunctional d ν =
      if (ν : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume then 1 else 0 := rfl

/-- Characterization of `absContFunctional d ν = 1`. -/
@[simp, grind =]
theorem absContFunctional_eq_one_iff {d : ℕ}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} :
    absContFunctional d ν = 1 ↔ (ν : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  classical
  rw [absContFunctional_def]
  split_ifs with h <;> simp [h]

/-- Indicator functional $\beta(\nu) = \mathbf{1}\{\mathrm{supp}(\nu) =
\overline{\mathrm{int}(\mathrm{supp}(\nu))}\}$ on Borel probability measures over $\mathbb{R}^d$. -/
def regularClosedFunctional (d : ℕ) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let _ := Classical.propDecidable
  if (ν : Measure (EuclideanSpace ℝ (Fin d))).support =
      closure (interior (ν : Measure (EuclideanSpace ℝ (Fin d))).support) then 1 else 0

/-- Definitional unfolding of `regularClosedFunctional`. -/
theorem regularClosedFunctional_def (d : ℕ)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    let _ := Classical.propDecidable
    regularClosedFunctional d ν =
      if (ν : Measure (EuclideanSpace ℝ (Fin d))).support =
        closure (interior (ν : Measure (EuclideanSpace ℝ (Fin d))).support) then 1 else 0 := rfl

/-- Characterization of `regularClosedFunctional d ν = 1`. -/
@[simp, grind =]
theorem regularClosedFunctional_eq_one_iff {d : ℕ}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} :
    regularClosedFunctional d ν = 1 ↔
      (ν : Measure (EuclideanSpace ℝ (Fin d))).support =
        closure (interior (ν : Measure (EuclideanSpace ℝ (Fin d))).support) := by
  classical
  rw [regularClosedFunctional_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Indicator functional $\gamma(\nu) = \mathbf{1}\{\mathrm{supp}(\nu)\text{ is standard with
respect to }\nu\}$ on Borel probability measures over $\mathbb{R}^d$. -/
def standardnessFunctional (d : ℕ) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  let _ := Classical.propDecidable
  if IsStandardWith (ν : Measure (EuclideanSpace ℝ (Fin d))).support
      (ν : Measure (EuclideanSpace ℝ (Fin d))) then 1 else 0

/-- Definitional unfolding of `standardnessFunctional`. -/
theorem standardnessFunctional_def (d : ℕ)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    let _ := Classical.propDecidable
    standardnessFunctional d ν =
      if IsStandardWith (ν : Measure (EuclideanSpace ℝ (Fin d))).support
          (ν : Measure (EuclideanSpace ℝ (Fin d))) then 1 else 0 := rfl

/-- Characterization of `standardnessFunctional d ν = 1`. -/
@[simp, grind =]
theorem standardnessFunctional_eq_one_iff {d : ℕ}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} :
    standardnessFunctional d ν = 1 ↔
      IsStandardWith (ν : Measure (EuclideanSpace ℝ (Fin d))).support
        (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [standardnessFunctional_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Weak (in-probability) consistent estimability of a functional $\phi$ on a family
$\mathcal{B}$ of Borel probability measures from i.i.d. finite samples. -/
def IsConsistentlyEstimableOn {X : Type*} [MeasurableSpace X]
    (B : Set (ProbabilityMeasure X)) (φ : ProbabilityMeasure X → ℝ) : Prop :=
  ∃ T : (n : ℕ) → (Fin n → X) → ℝ, (∀ n, Measurable (T n)) ∧
    ∀ ν ∈ B, ∀ ε > 0,
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (ν : Measure X)).real
        {x : Fin n → X | ε ≤ |T n x - φ ν|}) atTop (𝓝 0)

/-- Definitional unfolding of `IsConsistentlyEstimableOn`. -/
theorem isConsistentlyEstimableOn_def {X : Type*} [MeasurableSpace X]
    (B : Set (ProbabilityMeasure X)) (φ : ProbabilityMeasure X → ℝ) :
    IsConsistentlyEstimableOn B φ =
      (∃ T : (n : ℕ) → (Fin n → X) → ℝ, (∀ n, Measurable (T n)) ∧
        ∀ ν ∈ B, ∀ ε > 0,
          Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (ν : Measure X)).real
            {x : Fin n → X | ε ≤ |T n x - φ ν|}) atTop (𝓝 0)) := rfl

/-- Characterization of `IsConsistentlyEstimableOn`. -/
@[simp, grind =]
theorem isConsistentlyEstimableOn_iff {X : Type*} [MeasurableSpace X]
    {B : Set (ProbabilityMeasure X)} {φ : ProbabilityMeasure X → ℝ} :
    IsConsistentlyEstimableOn B φ ↔
      ∃ T : (n : ℕ) → (Fin n → X) → ℝ, (∀ n, Measurable (T n)) ∧
        ∀ ν ∈ B, ∀ ε > 0,
          Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ (ν : Measure X)).real
            {x : Fin n → X | ε ≤ |T n x - φ ν|}) atTop (𝓝 0) := Iff.rfl

/-- Almost-sure consistent estimability of a functional $\phi$ on $\mathcal{B}$ from an infinite
i.i.d. sequence of observations. -/
def IsASConsistentlyEstimableOn {X : Type*} [MeasurableSpace X]
    (B : Set (ProbabilityMeasure X)) (φ : ProbabilityMeasure X → ℝ) : Prop :=
  ∃ T : (n : ℕ) → (Fin n → X) → ℝ, (∀ n, Measurable (T n)) ∧
    ∀ ν ∈ B, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure X)),
      Tendsto (fun n ↦ T n (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (φ ν))

/-- Definitional unfolding of `IsASConsistentlyEstimableOn`. -/
theorem isASConsistentlyEstimableOn_def {X : Type*} [MeasurableSpace X]
    (B : Set (ProbabilityMeasure X)) (φ : ProbabilityMeasure X → ℝ) :
    IsASConsistentlyEstimableOn B φ =
      (∃ T : (n : ℕ) → (Fin n → X) → ℝ, (∀ n, Measurable (T n)) ∧
        ∀ ν ∈ B, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure X)),
          Tendsto (fun n ↦ T n (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (φ ν))) := rfl

/-- Almost-sure consistency implies in-probability consistency (`IsConsistentlyEstimableOn`). -/
theorem IsASConsistentlyEstimableOn.isConsistentlyEstimableOn {X : Type*} [MeasurableSpace X]
    {B : Set (ProbabilityMeasure X)} {φ : ProbabilityMeasure X → ℝ}
    (h : IsASConsistentlyEstimableOn B φ) : IsConsistentlyEstimableOn B φ := by
  obtain ⟨T, hTm, hTas⟩ := h
  refine ⟨T, hTm, fun ν hν ε hε ↦ ?_⟩
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ (ν : Measure X)
  have hpi : ∀ n : ℕ, P.map (fun ω (i : Fin n) ↦ ω i.val) =
      Measure.pi fun _ : Fin n ↦ (ν : Measure X) := fun n ↦ by
    have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → X) ↦ ω i.val) P :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (ν : Measure X)) (X := fun _ a ↦ a)
        fun _ ↦ measurable_id).precomp Fin.val_injective
    rw [hind.map_fun_eq_pi_map fun (i : Fin n) ↦
      ((measurable_pi_apply (i : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → X ↦ ω i.val) _)]
    simp [P, Measure.infinitePi_map_eval]
  let E : ℕ → Set (ℕ → X) := fun n ↦ {ω | ε ≤ |T n (fun i : Fin n ↦ ω i.val) - φ ν|}
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        (((hTm n).comp (measurable_pi_iff.mpr fun i : Fin n ↦
          measurable_pi_apply i.val)).sub measurable_const))
  have hE_eq : ∀ n, (Measure.pi fun _ : Fin n ↦ (ν : Measure X)).real
      {x : Fin n → X | ε ≤ |T n x - φ ν|} = P.real (E n) := fun n ↦ by
    have hm : MeasurableSet {x : Fin n → X | ε ≤ |T n x - φ ν|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hTm n).sub measurable_const))
    rw [← hpi n, measureReal_def, Measure.map_apply
      (measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply i.val) hm]
    rfl
  simp_rw [hE_eq]
  have hae_not : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
    filter_upwards [hTas ν hν] with ω hω
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω ε hε
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      simpa [E, Real.dist_eq, not_le] using hN n hn⟩
  have hlim_zero : Tendsto (fun n ↦ P (⋃ m ≥ n, E m)) atTop (𝓝 0) := by
    have hanti : Antitone fun n ↦ ⋃ m ≥ n, E m :=
      fun _ _ hmn ↦ Set.iUnion₂_mono' fun i hi ↦ ⟨i, hmn.trans hi, Set.Subset.rfl⟩
    have hnull : P (⋂ n, ⋃ m ≥ n, E m) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_not)
      intro ω hω hnot
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
      obtain ⟨m, hm, hmE⟩ := hω N
      exact hN m hm hmE
    have htop := tendsto_measure_iInter_atTop (μ := P)
      (fun n ↦ (MeasurableSet.iUnion fun m ↦ .iUnion fun _ ↦ hEm m).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rwa [hnull] at htop
  have hle : ∀ n, P.real (E n) ≤ (P (⋃ m ≥ n, E m)).toReal := fun n ↦
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.subset_iUnion₂_of_subset n (le_rfl : n ≥ n) Set.Subset.rfl))
  have hreal : Tendsto (fun n ↦ (P (⋃ m ≥ n, E m)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
    (fun _ ↦ measureReal_nonneg) hle

end Estimators

end Papers.arxiv_2306_16295
