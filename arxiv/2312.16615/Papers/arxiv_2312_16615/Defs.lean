module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Support

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases

/-!
# Constrained Quantization Definitions, Equilateral Geometry, and Uniform Measure

This module formalizes under standard Lean axioms the foundational definitions, equilateral
triangle geometry, uniform probability distribution, and horizontal reflection symmetry from
Sections 1 and 2 of Biteng, Caguiat, Deb, Roychowdhury, and Villanueva, *Constrained quantization
for a uniform distribution* (`arXiv:2312.16615v2`).

## Main declarations

- `Plane`, `pt`, `dist_pt_sq`: canonical two-dimensional Euclidean plane
  `EuclideanSpace ℝ (Fin 2)` with point constructor and squared-distance formulas.
- `distortionError`, `distortionError_coe_finset`, `constrainedQuantError`,
  `constrainedQuantError_antitone`, `limQuantError`, `tendsto_constrainedQuantError`,
  `IsOptimalPointSet`, `isOptimalPointSet_iff_forall_le`, `exists_isOptimalPointSet_of_isCompact`:
  general constrained quantization distortion $V(P; \alpha)$, $n$-th constrained quantization error
  $V_n(P)$, asymptotic limit $V_\infty(P)$, optimal $n$-point sets, and existence of optimal sets
  for compact constraints under finite second moment.
- `quantDimSeq`, `HasConstrainedQuantDim`, `constrainedQuantDim`, `quantCoeffSeq`,
  `HasConstrainedQuantCoeff`, `constrainedQuantCoeff`: constrained quantization dimension $D(P)$ and
  $\kappa$-dimensional constrained quantization coefficient.
- `vertexO`, `vertexA`, `vertexB`, `sideS1`, `sideS2`, `constraintSet`, `sideS1Pt`, `sideS2Pt`,
  `embedBase`, `sqDist2D`, `sqDistBase`, `sqDistBase_sideS1Pt_decomp`,
  `sqDistBase_sideS2Pt_decomp`: equilateral triangle geometry, constraint union $S = S_1 \cup S_2$,
  base embedding $x \mapsto (x, 0)$, and squared-distance orthogonal decompositions.
- `baseUniformMeasure1D`, `uniformDensity`, `baseUniformMeasure1D_eq_withDensity`,
  `baseUniformMeasure`, `distortionError_baseUniformMeasure_finset`, `paperDistortion`,
  `paperQuantError`, `IsPaperOptimalSet`, `exists_isPaperOptimalSet`: uniform probability
  distribution on $[0, 2]$ and its pushforward to the base of the equilateral triangle.
- `reflectX1`, `reflectX1Equiv`, `map_reflectX1_baseUniformMeasure`,
  `paperDistortion_image_reflectX1`, `isPaperOptimalSet_image_reflectX1_iff`: isometric reflection
  symmetry across $x = 1$ preserving the constraint set, measure, distortion error, and optimal
  point sets.

## Source correspondence

- Section 1 (`main.tex`, lines 217–244):
  - Equation `\label{Vr}` (lines 219–226): `distortionError`, `distortionError_coe_finset`,
    `constrainedQuantError`, `constrainedQuantError_antitone`, `limQuantError`,
    `tendsto_constrainedQuantError`, `IsOptimalPointSet`, `exists_isOptimalPointSet_of_isCompact`.
  - Constrained quantization dimension and $\kappa$-dimensional coefficient (lines 227–237):
    `quantDimSeq`, `HasConstrainedQuantDim`, `constrainedQuantDim`, `quantCoeffSeq`,
    `HasConstrainedQuantCoeff`, `constrainedQuantCoeff`.
  - Equilateral triangle and uniform measure setup (lines 239–243): `vertexO`, `vertexA`,
    `vertexB`, `sideS1`, `sideS2`, `constraintSet`, `baseUniformMeasure1D`, `baseUniformMeasure`.
- Section 2 (`main.tex`, lines 255–278):
  - Squared distances $\rho$ and density $f$ (lines 255–268): `embedBase`, `sqDist2D`, `sqDistBase`,
    `uniformDensity`, `baseUniformMeasure1D_eq_withDensity`.
  - Note 2.1 orthogonal distance decompositions (`\label{note11}`, lines 270–278):
    `sqDistBase_sideS1Pt_decomp`, `sqDistBase_sideS2Pt_decomp`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2312_16615

/-! ### 1. Canonical Euclidean Plane Carrier and Point Coordinates -/

/-- Canonical two-dimensional Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructs the point $(x, y) \in \mathbb{R}^2$ in `Plane`. -/
def pt (x y : ℝ) : Plane := !₂[x, y]

lemma pt_def (x y : ℝ) : pt x y = !₂[x, y] := rfl

@[simp, grind =] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp, grind =] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

@[simp]
lemma pt_eta (p : Plane) : pt (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma pt_inj {x₁ y₁ x₂ y₂ : ℝ} : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p : Plane ↦ p 0) h,
    by simpa using congrArg (fun p : Plane ↦ p 1) h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

lemma continuous_pt : Continuous (fun q : ℝ × ℝ ↦ pt q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma dist_sq_plane (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

/-- Squared Euclidean distance between `pt x₁ y₁` and `pt x₂ y₂`. -/
@[simp, grind =]
lemma dist_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_sq_plane, pt_zero, pt_one, pt_zero, pt_one]

lemma inner_plane (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ### 2. General Constrained Quantization on the Euclidean Plane -/

/-- Distortion error $V(P; \alpha) = \int \inf_{a \in \alpha} d(x, a)^2 \, dP(x)$ of a Borel
measure $P$ on `Plane` with respect to a point set $\alpha \subseteq \mathbb{R}^2$. -/
def distortionError (P : Measure Plane) (α : Set Plane) : ℝ := ∫ x, Metric.infDist x α ^ 2 ∂P

lemma distortionError_def (P : Measure Plane) (α : Set Plane) :
    distortionError P α = ∫ x, Metric.infDist x α ^ 2 ∂P := rfl

lemma distortionError_nonneg (P : Measure Plane) (α : Set Plane) : 0 ≤ distortionError P α :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma infDist_coe_finset {A : Finset Plane} (hA : A.Nonempty) (x : Plane) :
    Metric.infDist x (A : Set Plane) = A.inf' hA (fun a ↦ dist x a) := by
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a ↦ dist x a) hA
  rw [show A.inf' hA (fun a ↦ dist x a) = dist x a₀ from
    le_antisymm (Finset.inf'_le _ ha₀) (Finset.le_inf' hA _ hmin)]
  exact le_antisymm (Metric.infDist_le_dist_of_mem ha₀)
    ((Metric.le_infDist (Finset.coe_nonempty.2 hA)).2 fun a ha ↦ hmin a ha)

lemma infDist_sq_coe_finset {A : Finset Plane} (hA : A.Nonempty) (x : Plane) :
    Metric.infDist x (A : Set Plane) ^ 2 = A.inf' hA (fun a ↦ dist x a ^ 2) := by
  rw [infDist_coe_finset hA]
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image (fun a ↦ dist x a) hA
  rw [show A.inf' hA (fun a ↦ dist x a) = dist x a₀ from
    le_antisymm (Finset.inf'_le _ ha₀) (Finset.le_inf' hA _ hmin)]
  refine le_antisymm (Finset.le_inf' hA _ fun a ha ↦ ?_) (Finset.inf'_le _ ha₀)
  exact sq_le_sq.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hmin a ha)

/-- For a nonempty `Finset` $A$, `distortionError P A` equals the integral of the finite minimum
of squared distances. -/
theorem distortionError_coe_finset (P : Measure Plane) {A : Finset Plane} (hA : A.Nonempty) :
    distortionError P (A : Set Plane) = ∫ x, A.inf' hA (fun a ↦ dist x a ^ 2) ∂P :=
  integral_congr_ae (ae_of_all _ fun x ↦ infDist_sq_coe_finset hA x)

lemma integrable_dist_sq_of_integrable_zero {P : Measure Plane} [IsFiniteMeasure P]
    (hP : Integrable (fun x : Plane ↦ dist x 0 ^ 2) P) (a : Plane) :
    Integrable (fun x : Plane ↦ dist x a ^ 2) P := by
  refine ((hP.const_mul 2).add (integrable_const (2 * dist 0 a ^ 2))).mono'
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [dist_triangle x 0 a, dist_nonneg (x := x) (y := a), sq_nonneg (dist x 0 - dist 0 a)]

lemma integrable_infDist_sq {P : Measure Plane} [IsFiniteMeasure P]
    (hP : Integrable (fun x : Plane ↦ dist x 0 ^ 2) P) {α : Set Plane} (hα : α.Nonempty) :
    Integrable (fun x : Plane ↦ Metric.infDist x α ^ 2) P := by
  obtain ⟨a₀, ha₀⟩ := hα
  refine (integrable_dist_sq_of_integrable_zero hP a₀).mono'
    ((Metric.continuous_infDist_pt α).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.2 (by
    rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg dist_nonneg]
    exact Metric.infDist_le_dist_of_mem ha₀)

lemma distortionError_anti {P : Measure Plane} [IsFiniteMeasure P]
    (hP : Integrable (fun x : Plane ↦ dist x 0 ^ 2) P) {α β : Set Plane}
    (hα : α.Nonempty) (hαβ : α ⊆ β) :
    distortionError P β ≤ distortionError P α :=
  integral_mono (integrable_infDist_sq hP (hα.mono hαβ)) (integrable_infDist_sq hP hα) fun x ↦
    sq_le_sq.2 (by
      rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
      exact Metric.infDist_le_infDist_of_subset hαβ hα)

/-- The $n$-th constrained quantization error
$V_n(P) = \inf \{ V(P; \alpha) : \alpha \subseteq S,\; 1 \le \mathrm{card}(\alpha) \le n \}$. -/
def constrainedQuantError (P : Measure Plane) (S : Set Plane) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ α : Finset Plane,
    (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧ v = distortionError P (α : Set Plane)}

lemma constrainedQuantError_def (P : Measure Plane) (S : Set Plane) (n : ℕ) :
    constrainedQuantError P S n =
      sInf {v : ℝ | ∃ α : Finset Plane,
        (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧
          v = distortionError P (α : Set Plane)} := rfl

private lemma quantErrorSet_eq_setForm (P : Measure Plane) (S : Set Plane) (n : ℕ) :
    {v : ℝ | ∃ α : Finset Plane,
      (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧ v = distortionError P (α : Set Plane)} =
    {v : ℝ | ∃ α : Set Plane,
      α.Finite ∧ α ⊆ S ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧ v = distortionError P α} := by
  ext v; constructor
  · rintro ⟨α, hαS, h1, hn, rfl⟩
    exact ⟨(α : Set Plane), α.finite_toSet, hαS, by simpa using h1, by simpa using hn, rfl⟩
  · rintro ⟨α, hfin, hαS, h1, hn, rfl⟩
    exact ⟨hfin.toFinset, by simpa using hαS,
      by simpa [Set.ncard_eq_toFinset_card α hfin] using h1,
      by simpa [Set.ncard_eq_toFinset_card α hfin] using hn, by simp⟩

lemma bddBelow_constrainedQuantErrorSet (P : Measure Plane) (S : Set Plane) (n : ℕ) :
    BddBelow {v : ℝ | ∃ α : Finset Plane,
      (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧ v = distortionError P (α : Set Plane)} :=
  ⟨0, fun _ ⟨α, _, _, _, hv⟩ ↦ hv ▸ distortionError_nonneg P (α : Set Plane)⟩

lemma nonempty_constrainedQuantErrorSet (P : Measure Plane) {S : Set Plane} (hS : S.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) :
    {v : ℝ | ∃ α : Finset Plane,
      (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧
        v = distortionError P (α : Set Plane)}.Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hS
  exact ⟨distortionError P ({s₀} : Finset Plane), {s₀}, by simpa using hs₀, by simp, by simp [hn],
    rfl⟩

lemma constrainedQuantError_nonneg (P : Measure Plane) (S : Set Plane) (n : ℕ) :
    0 ≤ constrainedQuantError P S n :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hv⟩ ↦ hv ▸ distortionError_nonneg P _

lemma constrainedQuantError_le_of_finset {P : Measure Plane} {S : Set Plane} {n : ℕ}
    {α : Finset Plane} (hαS : (α : Set Plane) ⊆ S) (h1 : 1 ≤ α.card) (hn : α.card ≤ n) :
    constrainedQuantError P S n ≤ distortionError P (α : Set Plane) :=
  csInf_le (bddBelow_constrainedQuantErrorSet P S n) ⟨α, hαS, h1, hn, rfl⟩

lemma constrainedQuantError_le {P : Measure Plane} {S : Set Plane} {n : ℕ} {α : Set Plane}
    (hfin : α.Finite) (hαS : α ⊆ S) (h1 : 1 ≤ α.ncard) (hn : α.ncard ≤ n) :
    constrainedQuantError P S n ≤ distortionError P α := by
  rw [constrainedQuantError_def, quantErrorSet_eq_setForm]
  exact csInf_le (by rw [← quantErrorSet_eq_setForm]; exact bddBelow_constrainedQuantErrorSet P S n)
    ⟨α, hfin, hαS, h1, hn, rfl⟩

/-- Antitonicity of $V_n(P)$ in $n$ for $1 \le m \le n$ and nonempty $S$. -/
theorem constrainedQuantError_antitone (P : Measure Plane) {S : Set Plane} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hS : S.Nonempty) :
    constrainedQuantError P S n ≤ constrainedQuantError P S m :=
  csInf_le_csInf (bddBelow_constrainedQuantErrorSet P S n)
    (nonempty_constrainedQuantErrorSet P hS hm)
    fun _ ⟨α, hαS, h1, hαm, hv⟩ ↦ ⟨α, hαS, h1, hαm.trans hmn, hv⟩

/-- Asymptotic constrained quantization error $V_\infty(P) = \inf_{k \ge 0} V_{k+1}(P)$. -/
def limQuantError (P : Measure Plane) (S : Set Plane) : ℝ :=
  sInf ((fun k : ℕ ↦ constrainedQuantError P S (k + 1)) '' Set.univ)

lemma limQuantError_def (P : Measure Plane) (S : Set Plane) :
    limQuantError P S = sInf ((fun k : ℕ ↦ constrainedQuantError P S (k + 1)) '' Set.univ) := rfl

lemma limQuantError_nonneg (P : Measure Plane) (S : Set Plane) : 0 ≤ limQuantError P S := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨k, -, rfl⟩; exact constrainedQuantError_nonneg P S (k + 1)

lemma limQuantError_le (P : Measure Plane) (S : Set Plane) {n : ℕ} (hn : 1 ≤ n) :
    limQuantError P S ≤ constrainedQuantError P S n := by
  refine csInf_le ⟨0, ?_⟩ ⟨n - 1, Set.mem_univ _, congrArg (constrainedQuantError P S) (by omega)⟩
  rintro _ ⟨k, -, rfl⟩; exact constrainedQuantError_nonneg P S (k + 1)

/-- For any nonempty constraint $S$, $V_n(P)$ converges to $V_\infty(P)$ as $n \to \infty$. -/
theorem tendsto_constrainedQuantError (P : Measure Plane) {S : Set Plane} (hS : S.Nonempty) :
    Tendsto (constrainedQuantError P S) atTop (nhds (limQuantError P S)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (limQuantError_le P S hn)
  · have hbdd : BddBelow ((fun k : ℕ ↦ constrainedQuantError P S (k + 1)) '' Set.univ) :=
      ⟨0, by rintro _ ⟨j, -, rfl⟩; exact constrainedQuantError_nonneg P S (j + 1)⟩
    obtain ⟨_, ⟨k, -, rfl⟩, hkb⟩ :=
      (csInf_lt_iff hbdd ⟨_, 0, Set.mem_univ 0, rfl⟩).1 hb
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact (constrainedQuantError_antitone P (by omega) hn hS).trans_lt hkb

/-- Predicate asserting that $\alpha$ is an optimal set of $n$-points for $P$ on $S$. -/
def IsOptimalPointSet (P : Measure Plane) (S : Set Plane) (n : ℕ) (α : Set Plane) : Prop :=
  α.Finite ∧ α ⊆ S ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧ distortionError P α = constrainedQuantError P S n

lemma isOptimalPointSet_def (P : Measure Plane) (S : Set Plane) (n : ℕ) (α : Set Plane) :
    IsOptimalPointSet P S n α =
      (α.Finite ∧ α ⊆ S ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧
        distortionError P α = constrainedQuantError P S n) := rfl

@[simp, grind =]
lemma isOptimalPointSet_iff {P : Measure Plane} {S : Set Plane} {n : ℕ} {α : Set Plane} :
    IsOptimalPointSet P S n α ↔
      α.Finite ∧ α ⊆ S ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧
        distortionError P α = constrainedQuantError P S n := Iff.rfl

lemma IsOptimalPointSet.nonempty {P : Measure Plane} {S : Set Plane} {n : ℕ} {α : Set Plane}
    (h : IsOptimalPointSet P S n α) : α.Nonempty := by
  have h1 : 1 ≤ α.ncard := h.2.2.1
  exact Set.nonempty_of_ncard_ne_zero (by omega)

lemma isOptimalPointSet_coe_finset_iff {P : Measure Plane} {S : Set Plane} {n : ℕ}
    {α : Finset Plane} :
    IsOptimalPointSet P S n (α : Set Plane) ↔
      (α : Set Plane) ⊆ S ∧ 1 ≤ α.card ∧ α.card ≤ n ∧
        distortionError P (α : Set Plane) = constrainedQuantError P S n := by
  simp [IsOptimalPointSet, Set.ncard_coe_finset]

/-- Variational characterization of `IsOptimalPointSet`: $\alpha$ minimizes `distortionError P`
among all finite nonempty subsets of $S$ of cardinality at most $n$. -/
theorem isOptimalPointSet_iff_forall_le {P : Measure Plane} {S : Set Plane} {n : ℕ}
    {α : Set Plane} :
    IsOptimalPointSet P S n α ↔
      α.Finite ∧ α ⊆ S ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧
        ∀ β : Set Plane, β.Finite → β ⊆ S → 1 ≤ β.ncard → β.ncard ≤ n →
          distortionError P α ≤ distortionError P β := by
  refine ⟨fun ⟨hfin, hαS, h1, hn, heq⟩ ↦ ⟨hfin, hαS, h1, hn, fun β hβf hβS hβ1 hβn ↦ ?_⟩,
    fun ⟨hfin, hαS, h1, hn, hmin⟩ ↦ ⟨hfin, hαS, h1, hn, ?_⟩⟩
  · exact heq ▸ constrainedQuantError_le hβf hβS hβ1 hβn
  · refine le_antisymm ?_ (constrainedQuantError_le hfin hαS h1 hn)
    have hSne : S.Nonempty := (Set.nonempty_of_ncard_ne_zero (by omega)).mono hαS
    refine le_csInf (nonempty_constrainedQuantErrorSet P hSne (h1.trans hn)) ?_
    rintro _ ⟨γ, hγS, hγ1, hγn, rfl⟩
    exact hmin (γ : Set Plane) γ.finite_toSet hγS
      (by simpa [Set.ncard_coe_finset] using hγ1) (by simpa [Set.ncard_coe_finset] using hγn)

/-- Continuity of finite infima of continuous real-valued functions. -/
private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_cons_self a ∅)
      · have heq : (fun x : X ↦ (Finset.cons a t hat).inf' hs (fun i ↦ f i x)) =
            fun x : X ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
          ext x
          exact Finset.inf'_cons ht (fun i ↦ f i x)
        rw [heq]
        exact (hf a (Finset.mem_cons_self a t)).min
          (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Existence of an optimal $n$-point set for any finite Borel measure $P$ on `Plane` with finite
second moment and any nonempty compact constraint $S \subseteq \mathbb{R}^2$ ($n \ge 1$). -/
theorem exists_isOptimalPointSet_of_isCompact {P : Measure Plane} [IsFiniteMeasure P]
    (hP : Integrable (fun x : Plane ↦ dist x 0 ^ 2) P) {S : Set Plane}
    (hS : IsCompact S) (hSne : S.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset Plane, IsOptimalPointSet P S n (α : Set Plane) := by
  classical
  let I := Fin n
  have hIne : (Finset.univ : Finset I).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcompS : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let F : (I → S) → Plane → ℝ :=
    fun b x ↦ Finset.univ.inf' hIne (fun i : I ↦ dist x (b i).1 ^ 2)
  let Φ : (I → S) → ℝ := fun b ↦ ∫ x, F b x ∂P
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : Plane)
  have hR0 : 0 ≤ R := by
    obtain ⟨s₀, hs₀⟩ := hSne
    exact dist_nonneg.trans (Metric.mem_closedBall.1 (hR hs₀))
  let bound : Plane → ℝ := fun x ↦ 2 * dist x 0 ^ 2 + 2 * R ^ 2
  have hbound_int : Integrable bound P := (hP.const_mul 2).add (integrable_const _)
  have hΦ_cont : Continuous Φ := by
    refine MeasureTheory.continuous_of_dominated
      (fun b ↦ (continuous_finset_inf' hIne fun i _ ↦
        (continuous_id.dist continuous_const).pow 2).aestronglyMeasurable)
      (fun b ↦ ae_of_all _ fun x ↦ ?_) hbound_int
      (ae_of_all _ fun x ↦ continuous_finset_inf' hIne fun i _ ↦
        (continuous_const.dist (continuous_subtype_val.comp (continuous_apply i))).pow 2)
    have hnn : 0 ≤ F b x := Finset.le_inf' hIne _ fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hle : F b x ≤ dist x (b ⟨0, hn⟩).1 ^ 2 :=
      Finset.inf'_le (fun i : I ↦ dist x (b i).1 ^ 2) (Finset.mem_univ _)
    have hsR : dist (b ⟨0, hn⟩).1 0 ≤ R := Metric.mem_closedBall.1 (hR (b ⟨0, hn⟩).2)
    have htri : dist x (b ⟨0, hn⟩).1 ≤ dist x 0 + R := by
      calc dist x (b ⟨0, hn⟩).1 ≤ dist x 0 + dist 0 (b ⟨0, hn⟩).1 := dist_triangle _ _ _
        _ = dist x 0 + dist (b ⟨0, hn⟩).1 0 := by rw [dist_comm 0]
        _ ≤ dist x 0 + R := by linarith
    nlinarith [dist_nonneg (x := x) (y := (b ⟨0, hn⟩).1), sq_nonneg (dist x 0 - R)]
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨b₀, -, hb₀_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨fun _ ↦ ⟨s₀, hs₀⟩, Set.mem_univ _⟩ hΦ_cont.continuousOn
  let α₀ : Finset Plane := Finset.univ.image (fun i : I ↦ (b₀ i).1)
  have hα₀_sub : (α₀ : Set Plane) ⊆ S := by
    rintro p hp; rcases Finset.mem_image.1 hp with ⟨i, -, rfl⟩; exact (b₀ i).2
  have hΦ_eq : ∀ b : I → S, Φ b =
      distortionError P ((Finset.univ.image (fun i : I ↦ (b i).1) : Finset Plane) : Set Plane) := by
    intro b; rw [distortionError_coe_finset P (hIne.image _)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ le_antisymm ?_
      (Finset.le_inf' hIne _ fun i hi ↦
        Finset.inf'_le (fun a ↦ dist x a ^ 2) (Finset.mem_image_of_mem _ hi)))
    refine Finset.le_inf' (hIne.image _) _ fun a ha ↦ ?_
    rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
    exact Finset.inf'_le (fun j : I ↦ dist x (b j).1 ^ 2) hi
  have hα₀_1 : 1 ≤ α₀.card := Finset.card_pos.2 (hIne.image _)
  refine ⟨α₀, isOptimalPointSet_iff_forall_le.2
    ⟨α₀.finite_toSet, hα₀_sub, by simpa [Set.ncard_coe_finset] using hα₀_1,
      by simpa [Set.ncard_coe_finset] using Finset.card_image_le.trans (by simp [I]), ?_⟩⟩
  intro β hβf hβS hβ1 hβn
  let B : Finset Plane := hβf.toFinset
  have hB1 : 1 ≤ B.card := by simpa [B, Set.ncard_eq_toFinset_card β hβf] using hβ1
  have hBn : B.card ≤ n := by simpa [B, Set.ncard_eq_toFinset_card β hβf] using hβn
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.1 hB1
  let e : Fin B.card ≃ B := B.equivFin.symm
  let b : I → S := fun i ↦
    if hi : (i : ℕ) < B.card then ⟨(e ⟨i, hi⟩).1, hβS (hβf.mem_toFinset.1 (e ⟨i, hi⟩).2)⟩
    else ⟨a₁, hβS (hβf.mem_toFinset.1 ha₁)⟩
  have himg : Finset.univ.image (fun i : I ↦ (b i).1) = B := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i, rfl⟩; dsimp [b]; split_ifs with hi
      · exact (e ⟨i, hi⟩).2
      · exact ha₁
    · intro hp
      let k : Fin B.card := e.symm ⟨p, hp⟩
      refine ⟨⟨k.1, k.2.trans_le hBn⟩, ?_⟩
      have hk : ((⟨k.1, k.2.trans_le hBn⟩ : I) : ℕ) < B.card := k.2
      simp [b, hk, k]
  have hle : Φ b₀ ≤ Φ b := isMinOn_iff.1 hb₀_min b (Set.mem_univ b)
  rw [hΦ_eq b₀, hΦ_eq b, himg] at hle
  simpa [α₀, B] using hle

/-- Sequence defining the constrained quantization dimension:
$\frac{2 \log n}{-\log(V_n(P) - V_\infty(P))}$. -/
def quantDimSeq (P : Measure Plane) (S : Set Plane) (n : ℕ) : ℝ :=
  2 * Real.log (n : ℝ) / (-Real.log (constrainedQuantError P S n - limQuantError P S))

/-- Relational predicate asserting that $P$ with constraint $S$ has constrained quantization
dimension $D$. -/
def HasConstrainedQuantDim (P : Measure Plane) (S : Set Plane) (D : ℝ) : Prop :=
  (∀ᶠ n in atTop, constrainedQuantError P S (n + 1) < constrainedQuantError P S n) ∧
    Tendsto (quantDimSeq P S) atTop (nhds D)

@[simp, grind =]
lemma hasConstrainedQuantDim_iff {P : Measure Plane} {S : Set Plane} {D : ℝ} :
    HasConstrainedQuantDim P S D ↔
      (∀ᶠ n in atTop, constrainedQuantError P S (n + 1) < constrainedQuantError P S n) ∧
        Tendsto (quantDimSeq P S) atTop (nhds D) := Iff.rfl

/-- Value of the constrained quantization dimension $D(P)$ defined via `limUnder`. -/
def constrainedQuantDim (P : Measure Plane) (S : Set Plane) : ℝ := limUnder atTop (quantDimSeq P S)

/-- When `HasConstrainedQuantDim P S D` holds, `constrainedQuantDim P S` equals $D$. -/
theorem HasConstrainedQuantDim.constrainedQuantDim_eq {P : Measure Plane} {S : Set Plane} {D : ℝ}
    (h : HasConstrainedQuantDim P S D) : constrainedQuantDim P S = D := h.2.limUnder_eq

lemma eventually_sub_limQuantError_pos {P : Measure Plane} {S : Set Plane}
    (hstrict : ∀ᶠ n in atTop, constrainedQuantError P S (n + 1) < constrainedQuantError P S n) :
    ∀ᶠ n in atTop, 0 < constrainedQuantError P S n - limQuantError P S := by
  filter_upwards [hstrict, eventually_ge_atTop 1] with n hn _
  linarith [limQuantError_le P S (n := n + 1) (by omega)]

/-- Sequence defining the $\kappa$-dimensional constrained quantization coefficient:
$n^{2/\kappa} (V_n(P) - V_\infty(P))$. -/
def quantCoeffSeq (P : Measure Plane) (S : Set Plane) (κ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / κ) * (constrainedQuantError P S n - limQuantError P S)

/-- Relational predicate asserting that $P$ with constraint $S$ has $\kappa$-dimensional
constrained quantization coefficient $c$ ($\kappa > 0$). -/
def HasConstrainedQuantCoeff (P : Measure Plane) (S : Set Plane) (κ c : ℝ) : Prop :=
  0 < κ ∧ Tendsto (quantCoeffSeq P S κ) atTop (nhds c)

@[simp, grind =]
lemma hasConstrainedQuantCoeff_iff {P : Measure Plane} {S : Set Plane} {κ c : ℝ} :
    HasConstrainedQuantCoeff P S κ c ↔
      0 < κ ∧ Tendsto (quantCoeffSeq P S κ) atTop (nhds c) := Iff.rfl

/-- Value of the $\kappa$-dimensional constrained quantization coefficient via `limUnder`. -/
def constrainedQuantCoeff (P : Measure Plane) (S : Set Plane) (κ : ℝ) : ℝ :=
  limUnder atTop (quantCoeffSeq P S κ)

/-- When `HasConstrainedQuantCoeff P S κ c` holds, `constrainedQuantCoeff P S κ` equals $c$. -/
theorem HasConstrainedQuantCoeff.constrainedQuantCoeff_eq {P : Measure Plane} {S : Set Plane}
    {κ c : ℝ} (h : HasConstrainedQuantCoeff P S κ c) : constrainedQuantCoeff P S κ = c :=
  h.2.limUnder_eq

/-! ### 3. Equilateral Triangle Geometry, Uniform Measure, and Reflection Symmetry -/

/-- Origin vertex $O = (0, 0)$ of the equilateral triangle $\triangle OAB$. -/
def vertexO : Plane := pt 0 0

/-- Base vertex $A = (2, 0)$ of the equilateral triangle $\triangle OAB$. -/
def vertexA : Plane := pt 2 0

/-- Apex vertex $B = (1, \sqrt{3})$ of the equilateral triangle $\triangle OAB$. -/
def vertexB : Plane := pt 1 (Real.sqrt 3)

/-- Side length $|OA| = 2$ of the equilateral triangle $\triangle OAB$. -/
theorem dist_vertexO_vertexA : dist vertexO vertexA = 2 :=
  (sq_eq_sq₀ dist_nonneg (by norm_num)).1 (by simp [vertexO, vertexA])

/-- Side length $|OB| = 2$ of the equilateral triangle $\triangle OAB$. -/
theorem dist_vertexO_vertexB : dist vertexO vertexB = 2 := by
  refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
  rw [vertexO, vertexB, dist_pt_sq]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Side length $|AB| = 2$ of the equilateral triangle $\triangle OAB$. -/
theorem dist_vertexA_vertexB : dist vertexA vertexB = 2 := by
  refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
  rw [vertexA, vertexB, dist_pt_sq]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Parameterization $a \mapsto (a, \sqrt{3}\,a)$ of the line carrying side $S_1 = OB$. -/
def sideS1Pt (a : ℝ) : Plane := pt a (Real.sqrt 3 * a)

/-- Parameterization $b \mapsto (b, -\sqrt{3}(b - 2))$ of the line carrying side $S_2 = AB$. -/
def sideS2Pt (b : ℝ) : Plane := pt b (-Real.sqrt 3 * (b - 2))

@[simp, grind =] lemma sideS1Pt_zero (a : ℝ) : sideS1Pt a 0 = a := rfl
@[simp, grind =] lemma sideS1Pt_one (a : ℝ) : sideS1Pt a 1 = Real.sqrt 3 * a := rfl
@[simp, grind =] lemma sideS2Pt_zero (b : ℝ) : sideS2Pt b 0 = b := rfl
@[simp, grind =] lemma sideS2Pt_one (b : ℝ) : sideS2Pt b 1 = -Real.sqrt 3 * (b - 2) := rfl

lemma sideS1Pt_def (a : ℝ) : sideS1Pt a = pt a (Real.sqrt 3 * a) := rfl
lemma sideS2Pt_def (b : ℝ) : sideS2Pt b = pt b (-Real.sqrt 3 * (b - 2)) := rfl

lemma continuous_sideS1Pt : Continuous sideS1Pt :=
  continuous_pt.comp (continuous_id.prodMk (continuous_const.mul continuous_id))

lemma continuous_sideS2Pt : Continuous sideS2Pt :=
  continuous_pt.comp
    (continuous_id.prodMk (continuous_const.mul (continuous_id.sub continuous_const)))

/-- Left side $S_1 = \{(x, y) \in \mathbb{R}^2 : 0 \le x \le 1 \text{ and } y = \sqrt{3}\,x\}$. -/
def sideS1 : Set Plane := {p | ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p = pt x (Real.sqrt 3 * x)}

/-- Right side
$S_2 = \{(x, y) \in \mathbb{R}^2 : 1 \le x \le 2 \text{ and } y = -\sqrt{3}(x - 2)\}$. -/
def sideS2 : Set Plane := {p | ∃ x : ℝ, 1 ≤ x ∧ x ≤ 2 ∧ p = pt x (-Real.sqrt 3 * (x - 2))}

/-- Constraint set $S = S_1 \cup S_2$ consisting of the two non-base sides of $\triangle OAB$. -/
def constraintSet : Set Plane := sideS1 ∪ sideS2

@[simp, grind =]
lemma mem_sideS1_iff {p : Plane} :
    p ∈ sideS1 ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = Real.sqrt 3 * p 0 :=
  ⟨fun ⟨_, h0, h1, hp⟩ ↦ hp ▸ ⟨h0, h1, rfl⟩,
    fun ⟨h0, h1, hy⟩ ↦ ⟨p 0, h0, h1, by rw [← hy, pt_eta]⟩⟩

@[simp, grind =]
lemma mem_sideS2_iff {p : Plane} :
    p ∈ sideS2 ↔ 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = -Real.sqrt 3 * (p 0 - 2) :=
  ⟨fun ⟨_, h1, h2, hp⟩ ↦ hp ▸ ⟨h1, h2, rfl⟩,
    fun ⟨h1, h2, hy⟩ ↦ ⟨p 0, h1, h2, by rw [← hy, pt_eta]⟩⟩

lemma sideS1_eq_image : sideS1 = sideS1Pt '' Set.Icc 0 1 := by
  ext p; simp only [mem_sideS1_iff, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨h0, h1, hy⟩ ↦ ⟨p 0, ⟨h0, h1⟩, by rw [sideS1Pt, ← hy, pt_eta]⟩,
    fun ⟨a, ⟨ha0, ha1⟩, hp⟩ ↦ hp ▸ ⟨ha0, ha1, rfl⟩⟩

lemma sideS2_eq_image : sideS2 = sideS2Pt '' Set.Icc 1 2 := by
  ext p; simp only [mem_sideS2_iff, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2, hy⟩ ↦ ⟨p 0, ⟨h1, h2⟩, by rw [sideS2Pt, ← hy, pt_eta]⟩,
    fun ⟨b, ⟨hb1, hb2⟩, hp⟩ ↦ hp ▸ ⟨hb1, hb2, rfl⟩⟩

lemma sideS1_inter_sideS2 : sideS1 ∩ sideS2 = {vertexB} := by
  ext p; simp only [Set.mem_inter_iff, mem_sideS1_iff, mem_sideS2_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, h1, hy⟩, ⟨h1', _, _⟩⟩ ↦ ?_, fun hp ↦ hp ▸ by simp [vertexB]; ring⟩
  have hx : p 0 = 1 := le_antisymm h1 h1'
  rw [← pt_eta p, hx, hy, hx, mul_one]; rfl

/-- Compactness of side $S_1$. -/
theorem isCompact_sideS1 : IsCompact sideS1 :=
  sideS1_eq_image ▸ isCompact_Icc.image continuous_sideS1Pt

/-- Compactness of side $S_2$. -/
theorem isCompact_sideS2 : IsCompact sideS2 :=
  sideS2_eq_image ▸ isCompact_Icc.image continuous_sideS2Pt

/-- Compactness of the constraint set $S = S_1 \cup S_2$. -/
theorem isCompact_constraintSet : IsCompact constraintSet :=
  isCompact_sideS1.union isCompact_sideS2

/-- Closedness of the constraint set $S = S_1 \cup S_2$. -/
theorem isClosed_constraintSet : IsClosed constraintSet := isCompact_constraintSet.isClosed

/-- Nonemptiness of the constraint set $S = S_1 \cup S_2$. -/
theorem constraintSet_nonempty : constraintSet.Nonempty := ⟨vertexO, Or.inl (by simp [vertexO])⟩

lemma eq_of_mem_constraintSet_of_coord_zero_eq {p q : Plane}
    (hp : p ∈ constraintSet) (hq : q ∈ constraintSet) (h0 : p 0 = q 0) : p = q := by
  rw [← pt_eta p, ← pt_eta q, h0]
  rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
  · rw [mem_sideS1_iff] at hp1 hq1; rw [hp1.2.2, hq1.2.2, h0]
  · rw [mem_sideS1_iff] at hp1; rw [mem_sideS2_iff] at hq2
    have hx : q 0 = 1 := le_antisymm (h0 ▸ hp1.2.1) hq2.1
    rw [hp1.2.2, hq2.2.2, h0, hx]; ring_nf
  · rw [mem_sideS2_iff] at hp2; rw [mem_sideS1_iff] at hq1
    have hx : q 0 = 1 := le_antisymm hq1.2.1 (h0 ▸ hp2.1)
    rw [hp2.2.2, hq1.2.2, h0, hx]; ring_nf
  · rw [mem_sideS2_iff] at hp2 hq2; rw [hp2.2.2, hq2.2.2, h0]

/-- Isometric embedding $x \mapsto (x, 0)$ of the real line onto the horizontal axis in `Plane`. -/
def embedBase (x : ℝ) : Plane := pt x 0

lemma embedBase_def (x : ℝ) : embedBase x = pt x 0 := rfl

@[simp, grind =] lemma embedBase_zero (x : ℝ) : embedBase x 0 = x := rfl
@[simp, grind =] lemma embedBase_one (x : ℝ) : embedBase x 1 = 0 := rfl

/-- `embedBase` is an isometric embedding from $\mathbb{R}$ into `Plane`. -/
theorem isometry_embedBase : Isometry embedBase :=
  Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    rw [embedBase, embedBase, dist_pt_sq, Real.dist_eq, sq_abs]; ring

/-- Squared Euclidean distance $\rho((a, b), (c, d)) = (a - c)^2 + (b - d)^2$ on `Plane`. -/
def sqDist2D (p q : Plane) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

@[simp, grind =]
lemma sqDist2D_eq_dist_sq (p q : Plane) : sqDist2D p q = dist p q ^ 2 :=
  (dist_sq_plane p q).symm

/-- Squared Euclidean distance $\rho(x, (a, b)) = (x - a)^2 + b^2$ between $(x, 0)$ and
$(a, b)$. -/
def sqDistBase (x : ℝ) (p : Plane) : ℝ := (x - p 0) ^ 2 + p 1 ^ 2

lemma sqDistBase_def (x : ℝ) (p : Plane) : sqDistBase x p = (x - p 0) ^ 2 + p 1 ^ 2 := rfl

@[simp, grind =]
lemma sqDistBase_eq_dist_sq (x : ℝ) (p : Plane) :
    sqDistBase x p = dist (embedBase x) p ^ 2 := by
  rw [sqDistBase, dist_sq_plane, embedBase_zero, embedBase_one, zero_sub, neg_sq]

/-- Squared distance $(x - a)^2 + 3a^2$ between $(x, 0)$ and $(a, \sqrt{3}\,a) \in S_1$. -/
theorem sqDistBase_sideS1Pt (x a : ℝ) :
    sqDistBase x (sideS1Pt a) = (x - a) ^ 2 + 3 * a ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc sqDistBase x (sideS1Pt a) = (x - a) ^ 2 + Real.sqrt 3 ^ 2 * a ^ 2 := by
          dsimp [sqDistBase]; ring
    _ = (x - a) ^ 2 + 3 * a ^ 2 := by rw [h3]

/-- Orthogonal decomposition $\rho(x, (a, \sqrt{3}\,a)) = \frac{3}{4} x^2 + \frac{1}{4}(x - 4a)^2$
relative to the perpendicular foot $(4a, 0)$ on the base line. -/
theorem sqDistBase_sideS1Pt_decomp (x a : ℝ) :
    sqDistBase x (sideS1Pt a) = 3 / 4 * x ^ 2 + 1 / 4 * (x - 4 * a) ^ 2 := by
  rw [sqDistBase_sideS1Pt]; ring

/-- Squared distance $(x - b)^2 + 3(b - 2)^2$ between $(x, 0)$ and
$(b, -\sqrt{3}(b - 2)) \in S_2$. -/
theorem sqDistBase_sideS2Pt (x b : ℝ) :
    sqDistBase x (sideS2Pt b) = (x - b) ^ 2 + 3 * (b - 2) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc sqDistBase x (sideS2Pt b) = (x - b) ^ 2 + Real.sqrt 3 ^ 2 * (b - 2) ^ 2 := by
          dsimp [sqDistBase]; ring
    _ = (x - b) ^ 2 + 3 * (b - 2) ^ 2 := by rw [h3]

/-- Orthogonal decomposition
$\rho(x, (b, -\sqrt{3}(b - 2))) = \frac{3}{4}(2 - x)^2 + \frac{1}{4}(x - (4b - 6))^2$ relative to
the perpendicular foot $(4b - 6, 0)$ on the base line. -/
theorem sqDistBase_sideS2Pt_decomp (x b : ℝ) :
    sqDistBase x (sideS2Pt b) = 3 / 4 * (2 - x) ^ 2 + 1 / 4 * (x - (4 * b - 6)) ^ 2 := by
  rw [sqDistBase_sideS2Pt]; ring

/-- Uniform probability measure on $[0, 2] \subseteq \mathbb{R}$. -/
def baseUniformMeasure1D : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2

lemma baseUniformMeasure1D_def :
    baseUniformMeasure1D = TauCeti.Probability.uniformMeasure 0 2 := rfl

/-- `baseUniformMeasure1D` is a Borel probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_baseUniformMeasure1D :
    IsProbabilityMeasure baseUniformMeasure1D :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Topological support of `baseUniformMeasure1D` is the closed interval $[0, 2]$. -/
theorem support_baseUniformMeasure1D :
    baseUniformMeasure1D.support = Set.Icc 0 2 :=
  TauCeti.Probability.support_uniformMeasure (by norm_num)

/-- Probability density function $f(x) = \frac{1}{2} \mathbf{1}_{[0, 2]}(x)$ of
`baseUniformMeasure1D`. -/
def uniformDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 2 then (1 / 2 : ℝ) else 0

/-- `baseUniformMeasure1D` is Lebesgue measure weighted by `uniformDensity`. -/
theorem baseUniformMeasure1D_eq_withDensity :
    baseUniformMeasure1D = volume.withDensity (fun x ↦ ENNReal.ofReal (uniformDensity x)) := by
  rw [baseUniformMeasure1D, TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(mem_ae_iff.2 (by rw [compl_compl]; exact measure_singleton 0) :
    ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ))] with x hx
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]; congr 1
  by_cases hmem : x ∈ Set.Ioc (0 : ℝ) 2
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem]
    simp [uniformDensity, hmem.1.le, hmem.2]
  · have hncc : ¬ (0 ≤ x ∧ x ≤ 2) := fun ⟨h0x, hx2⟩ ↦
      hmem ⟨lt_of_le_of_ne h0x (Ne.symm hx), hx2⟩
    rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem]; simp [uniformDensity, hncc]

/-- Uniform probability measure $P$ on $[0, 2] \times \{0\} \subseteq \mathbb{R}^2$. -/
def baseUniformMeasure : Measure Plane := baseUniformMeasure1D.map embedBase

lemma baseUniformMeasure_def : baseUniformMeasure = baseUniformMeasure1D.map embedBase := rfl

/-- `baseUniformMeasure` is a Borel probability measure on `Plane`. -/
instance isProbabilityMeasure_baseUniformMeasure : IsProbabilityMeasure baseUniformMeasure where
  measure_univ := by
    rw [baseUniformMeasure,
      Measure.map_apply isometry_embedBase.continuous.measurable MeasurableSet.univ]; simp

/-- `baseUniformMeasure` is atomless (every singleton in `Plane` has measure zero). -/
instance nullSingletonClass_baseUniformMeasure : NullSingletonClass baseUniformMeasure where
  measure_singleton p := by
    rw [baseUniformMeasure,
      Measure.map_apply isometry_embedBase.continuous.measurable (measurableSet_singleton p)]
    refine measure_mono_null (s := embedBase ⁻¹' {p}) (t := {p 0})
      (fun x hx ↦ by simpa using congrArg (fun q : Plane ↦ q 0) hx) ?_
    rw [baseUniformMeasure1D, TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton (p 0)), mul_zero]

lemma baseUniformMeasure_compl_base_eq_zero :
    baseUniformMeasure ((embedBase '' Set.Icc 0 2)ᶜ) = 0 := by
  have hmeas : MeasurableSet (embedBase '' Set.Icc 0 2) :=
    (isCompact_Icc.image isometry_embedBase.continuous).isClosed.measurableSet
  rw [baseUniformMeasure, Measure.map_apply isometry_embedBase.continuous.measurable hmeas.compl]
  exact measure_mono_null (t := (Set.Ioc 0 2)ᶜ)
    (fun x hx hxIoc ↦ hx ⟨x, Set.Ioc_subset_Icc_self hxIoc, rfl⟩)
    (mem_ae_iff.1 (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 2)))

lemma integrable_dist_sq_zero_baseUniformMeasure :
    Integrable (fun p : Plane ↦ dist p 0 ^ 2) baseUniformMeasure := by
  have hcont : Continuous (fun p : Plane ↦ dist p 0 ^ 2) := by fun_prop
  rw [baseUniformMeasure, integrable_map_measure hcont.aestronglyMeasurable
    isometry_embedBase.continuous.aemeasurable]
  exact TauCeti.Probability.integrable_uniformMeasure
    ((hcont.comp isometry_embedBase.continuous).continuousOn.integrableOn_compact isCompact_Icc
      |>.mono_set Set.Ioc_subset_Icc_self)

/-- Integral reduction of `distortionError baseUniformMeasure` for any nonempty finite set
$\alpha \subseteq \mathbb{R}^2$ to one-dimensional integration over $[0, 2]$. -/
theorem distortionError_baseUniformMeasure_finset {α : Finset Plane} (hα : α.Nonempty) :
    distortionError baseUniformMeasure (α : Set Plane) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..2, α.inf' hα (fun a ↦ sqDistBase x a) := by
  have hcont : Continuous (fun p : Plane ↦ α.inf' hα (fun a ↦ dist p a ^ 2)) :=
    continuous_finset_inf' hα fun a _ ↦ by fun_prop
  rw [distortionError_coe_finset _ hα, baseUniformMeasure,
    integral_map isometry_embedBase.continuous.aemeasurable hcont.aestronglyMeasurable,
    baseUniformMeasure1D, TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Paper-specific distortion error $V(P; \alpha)$ for `baseUniformMeasure`. -/
abbrev paperDistortion (α : Set Plane) : ℝ := distortionError baseUniformMeasure α

/-- Paper-specific $n$-th constrained quantization error $V_n(P)$. -/
abbrev paperQuantError (n : ℕ) : ℝ := constrainedQuantError baseUniformMeasure constraintSet n

/-- Paper-specific predicate for an optimal set of $n$-points on `constraintSet`. -/
abbrev IsPaperOptimalSet (n : ℕ) (α : Set Plane) : Prop :=
  IsOptimalPointSet baseUniformMeasure constraintSet n α

/-- Existence of an optimal set of $n$-points on `constraintSet` for every $n \ge 1$. -/
theorem exists_isPaperOptimalSet {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset Plane, IsPaperOptimalSet n (α : Set Plane) :=
  exists_isOptimalPointSet_of_isCompact integrable_dist_sq_zero_baseUniformMeasure
    isCompact_constraintSet constraintSet_nonempty hn

/-- Horizontal reflection $(x, y) \mapsto (2 - x, y)$ across $x = 1$. -/
def reflectX1 (p : Plane) : Plane := pt (2 - p 0) (p 1)

@[simp, grind =] lemma reflectX1_zero (p : Plane) : reflectX1 p 0 = 2 - p 0 := rfl
@[simp, grind =] lemma reflectX1_one (p : Plane) : reflectX1 p 1 = p 1 := rfl

@[simp]
lemma reflectX1_involutive (p : Plane) : reflectX1 (reflectX1 p) = p := by
  ext i; fin_cases i <;> simp [reflectX1]

/-- `reflectX1` is an isometry of `Plane`. -/
theorem isometry_reflectX1 : Isometry reflectX1 :=
  Isometry.of_dist_eq fun p q ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    rw [reflectX1, reflectX1, dist_pt_sq, dist_sq_plane]; ring

/-- Isometric equivalence bundled from `reflectX1`. -/
def reflectX1Equiv : Plane ≃ᵢ Plane where
  toFun := reflectX1
  invFun := reflectX1
  left_inv := reflectX1_involutive
  right_inv := reflectX1_involutive
  isometry_toFun := isometry_reflectX1

@[simp] lemma reflectX1Equiv_apply (p : Plane) : reflectX1Equiv p = reflectX1 p := rfl

@[simp]
lemma reflectX1_sideS1Pt (a : ℝ) : reflectX1 (sideS1Pt a) = sideS2Pt (2 - a) := by
  ext i; fin_cases i <;> simp [reflectX1, sideS1Pt, sideS2Pt]

@[simp]
lemma reflectX1_sideS2Pt (b : ℝ) : reflectX1 (sideS2Pt b) = sideS1Pt (2 - b) := by
  ext i; fin_cases i
  · simp [reflectX1, sideS1Pt, sideS2Pt]
  · simp [reflectX1, sideS1Pt, sideS2Pt]; ring

/-- Horizontal reflection `reflectX1` maps side $S_1$ onto side $S_2$. -/
@[simp]
theorem image_reflectX1_sideS1 : reflectX1 '' sideS1 = sideS2 := by
  ext p; simp only [Set.mem_image, mem_sideS1_iff, mem_sideS2_iff]; constructor
  · rintro ⟨q, ⟨hq0, hq1, hqy⟩, rfl⟩
    exact ⟨by linarith [reflectX1_zero q], by linarith [reflectX1_zero q],
      by rw [reflectX1_one, reflectX1_zero, hqy]; ring⟩
  · rintro ⟨hp1, hp2, hpy⟩
    exact ⟨reflectX1 p, ⟨by linarith [reflectX1_zero p], by linarith [reflectX1_zero p],
      by rw [reflectX1_one, reflectX1_zero, hpy]; ring⟩, reflectX1_involutive p⟩

/-- Horizontal reflection `reflectX1` maps side $S_2$ onto side $S_1$. -/
@[simp]
theorem image_reflectX1_sideS2 : reflectX1 '' sideS2 = sideS1 := by
  rw [← image_reflectX1_sideS1, ← Set.image_comp]; simp

/-- Horizontal reflection `reflectX1` preserves the constraint set $S_1 \cup S_2$. -/
@[simp]
theorem image_reflectX1_constraintSet : reflectX1 '' constraintSet = constraintSet := by
  rw [constraintSet, Set.image_union, image_reflectX1_sideS1, image_reflectX1_sideS2,
    Set.union_comm]

private lemma map_two_sub_baseUniformMeasure1D :
    baseUniformMeasure1D.map (fun x : ℝ ↦ 2 - x) = baseUniformMeasure1D := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, baseUniformMeasure1D,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  congr 1
  have hpre : (fun x : ℝ ↦ 2 - x) ⁻¹' s ∩ Set.Ioc 0 2 =
      (fun x : ℝ ↦ 2 - x) ⁻¹' (s ∩ Set.Ico 0 2) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hvol : volume ((fun x : ℝ ↦ 2 - x) ⁻¹' (s ∩ Set.Ico 0 2)) = volume (s ∩ Set.Ico 0 2) := by
    have := congrArg (fun μ : Measure ℝ ↦ μ (s ∩ Set.Ico 0 2))
      (Measure.map_sub_left_eq_self volume 2)
    rwa [Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ico)] at this
  rw [hpre, hvol]; refine measure_congr ?_
  have h02 : ({(0 : ℝ), 2} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    mem_ae_iff.2 (by rw [compl_compl]; exact (Set.toFinite {(0 : ℝ), 2}).measure_zero volume)
  filter_upwards [h02] with x hx
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc]
  exact ⟨fun ⟨hsx, h0, h2⟩ ↦ ⟨hsx, lt_of_le_of_ne h0 (Ne.symm hx.1), h2.le⟩,
    fun ⟨hsx, h0, h2⟩ ↦ ⟨hsx, h0.le, lt_of_le_of_ne h2 hx.2⟩⟩

/-- Pushforward of `baseUniformMeasure` under `reflectX1` equals `baseUniformMeasure`. -/
@[simp]
theorem map_reflectX1_baseUniformMeasure :
    baseUniformMeasure.map reflectX1 = baseUniformMeasure := by
  rw [baseUniformMeasure, Measure.map_map isometry_reflectX1.continuous.measurable
    isometry_embedBase.continuous.measurable]
  have hcomp : reflectX1 ∘ embedBase = embedBase ∘ (fun x : ℝ ↦ 2 - x) := by
    ext x i; fin_cases i <;> rfl
  rw [hcomp, ← Measure.map_map isometry_embedBase.continuous.measurable (by fun_prop),
    map_two_sub_baseUniformMeasure1D]

/-- `paperDistortion` is invariant under horizontal reflection `reflectX1`. -/
@[simp]
theorem paperDistortion_image_reflectX1 (α : Set Plane) :
    paperDistortion (reflectX1 '' α) = paperDistortion α := by
  have hinf : ∀ x : Plane, Metric.infDist (reflectX1 x) (reflectX1 '' α) = Metric.infDist x α := by
    intro x; simp only [Metric.infDist]; congr 1
    refine le_antisymm (Metric.le_infEDist.2 fun a ha ↦ ?_) (Metric.le_infEDist.2 ?_)
    · exact (Metric.infEDist_le_edist_of_mem
        (Set.mem_image_of_mem reflectX1 ha)).trans_eq (isometry_reflectX1.edist_eq x a)
    · rintro _ ⟨a, ha, rfl⟩
      exact (isometry_reflectX1.edist_eq _ _).symm ▸ Metric.infEDist_le_edist_of_mem ha
  calc paperDistortion (reflectX1 '' α)
      = ∫ x, Metric.infDist x (reflectX1 '' α) ^ 2 ∂(baseUniformMeasure.map reflectX1) := by
          rw [map_reflectX1_baseUniformMeasure, paperDistortion, distortionError]
    _ = ∫ x, Metric.infDist (reflectX1 x) (reflectX1 '' α) ^ 2 ∂baseUniformMeasure :=
          integral_map isometry_reflectX1.continuous.aemeasurable
            ((Metric.continuous_infDist_pt _).pow 2).aestronglyMeasurable
    _ = paperDistortion α := by simp only [hinf, paperDistortion, distortionError]

/-- Optimality on `constraintSet` is invariant under `reflectX1`. -/
theorem isPaperOptimalSet_image_reflectX1_iff {n : ℕ} {α : Set Plane} :
    IsPaperOptimalSet n (reflectX1 '' α) ↔ IsPaperOptimalSet n α := by
  have hinj : Function.Injective reflectX1 := reflectX1Equiv.injective
  constructor
  · rintro ⟨hfin, hsub, h1, hn, herr⟩
    have hncard : (reflectX1 '' α).ncard = α.ncard := Set.ncard_image_of_injective α hinj
    rw [hncard] at h1 hn
    change paperDistortion (reflectX1 '' α) = paperQuantError n at herr
    rw [paperDistortion_image_reflectX1] at herr
    refine ⟨hfin.of_finite_image hinj.injOn, fun p hp ↦ ?_, h1, hn, herr⟩
    have := hsub ⟨p, hp, rfl⟩
    rwa [← image_reflectX1_constraintSet, hinj.mem_set_image] at this
  · rintro ⟨hfin, hsub, h1, hn, herr⟩
    have hncard : (reflectX1 '' α).ncard = α.ncard := Set.ncard_image_of_injective α hinj
    exact ⟨hfin.image reflectX1, (Set.image_mono hsub).trans_eq image_reflectX1_constraintSet,
      by omega, by omega, (paperDistortion_image_reflectX1 α).trans herr⟩

end Papers.arxiv_2312_16615
