module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Sarkar, Megha Pandey, Tanmoy Som,
   B. S. Choudhury, "Generalized Hausdorff metric on $S_{b}$-metric space and some fixed point
   results", arXiv:2303.02619, https://arxiv.org/abs/2303.02619. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SbMetricSpace.Hyperspace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# Symmetric $S_b$-Metric Spaces, Balls, Completeness, and Foundational Examples

This module formalizes Section 1 (`Introduction`) of Jayanta Sarkar, Megha Pandey, Tanmoy Som,
and B. S. Choudhury, *Generalized Hausdorff metric on $S_{b}$-metric space and some fixed point
results* (`arXiv:2303.02619` / `arXiv:2303.02619v1`).

## Main declarations

- `Papers.arxiv_2303_02619.IsSbMetricSpace`,
  `Papers.arxiv_2303_02619.IsSymmetricSbMetricSpace`: Definition 1.1 and Remark 1.2 on canonical
  `SbMetric` predicates.
- `Papers.arxiv_2303_02619.realLinearSbMetric`,
  `Papers.arxiv_2303_02619.example1_i_isSymmetricSbMetric`,
  `Papers.arxiv_2303_02619.normedLinearSbMetric`,
  `Papers.arxiv_2303_02619.example1_ii_isSymmetricSbMetric`,
  `Papers.arxiv_2303_02619.example1_ii_euclidean_isSymmetricSbMetric`,
  `Papers.arxiv_2303_02619.metricLinearSbMetric`,
  `Papers.arxiv_2303_02619.example1_iii_isSymmetricSbMetric`: Examples 1.1(i)–(iii).
- `Papers.arxiv_2303_02619.openBall`, `Papers.arxiv_2303_02619.closedBall`,
  `Papers.arxiv_2303_02619.ConvergesTo`, `Papers.arxiv_2303_02619.IsCauchySeq`,
  `Papers.arxiv_2303_02619.IsComplete`, `Papers.arxiv_2303_02619.diam`,
  `Papers.arxiv_2303_02619.IsBoundedSet`, `Papers.arxiv_2303_02619.IsLimitPoint`,
  `Papers.arxiv_2303_02619.IsClosedSet`: Definitions 1.3–1.5.

## Source correspondence

- `Sb_metric_space.tex` (`arXiv:2303.02619v1`):
  - Definition 1.1 (lines 178–185): `IsSbMetricSpace`, `isSbMetricSpace_def`,
    `isSbMetricSpace_iff`.
  - Examples 1.1(i)–(iii) (lines 187–192): `realLinearSbMetric`,
    `example1_i_isSymmetricSbMetric`, `normedLinearSbMetric`, `example1_ii_isSymmetricSbMetric`,
    `example1_ii_euclidean_isSymmetricSbMetric`, `metricLinearSbMetric`,
    `example1_iii_isSymmetricSbMetric`.
  - Remark 1.2 (lines 194–198): `IsSymmetricSbMetricSpace`, `isSymmetricSbMetricSpace_def`,
    `isSymmetricSbMetricSpace_iff`.
  - Definition 1.3 (lines 199–202): `openBall`, `openBall_def`, `mem_openBall_iff`,
    `closedBall`, `closedBall_def`, `mem_closedBall_iff`.
  - Definition 1.4 (lines 204–210): `ConvergesTo`, `convergesTo_def`, `convergesTo_iff`,
    `IsCauchySeq`, `isCauchySeq_def`, `isCauchySeq_iff`, `IsComplete`, `isComplete_def`,
    `isComplete_iff`.
  - Definition 1.5 (lines 212–221): `diam`, `diam_def`, `IsBoundedSet`, `isBoundedSet_def`,
    `isBoundedSet_iff`, `IsLimitPoint`, `isLimitPoint_def`, `isLimitPoint_iff`,
    `IsClosedSet`, `isClosedSet_def`, `isClosedSet_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02619

open PaperLib

/-! ### Definition 1.1 & Remark 1.2: $S_b$-Metric and Symmetric $S_b$-Metric Spaces -/

section CoreDefinitions

variable {H : Type*}

/-- Definition 1.1: $(\mathcal{H}, S_b, s)$ is an *$S_b$-metric space* with constant $s \ge 1$
if $S_b$ is nonnegative, $S_b(u, w, v) = 0 \iff u = w = v$, and
$S_b(u, w, v) \le s [S_b(u, u, t) + S_b(w, w, t) + S_b(v, v, t)]$. -/
def IsSbMetricSpace (s : ℝ) (S_b : H → H → H → ℝ) : Prop :=
  SbMetric.IsSbMetric s S_b

/-- Definitional unfolding of `IsSbMetricSpace`. -/
lemma isSbMetricSpace_def (s : ℝ) (S_b : H → H → H → ℝ) :
    IsSbMetricSpace s S_b = SbMetric.IsSbMetric s S_b := rfl

/-- Unfolding characterization of `IsSbMetricSpace`. -/
@[simp, grind =]
lemma isSbMetricSpace_iff {s : ℝ} {S_b : H → H → H → ℝ} :
    IsSbMetricSpace s S_b ↔ SbMetric.IsSbMetric s S_b := Iff.rfl

/-- Remark 1.2: $(\mathcal{H}, S_b, s)$ is a *symmetric $S_b$-metric space* if it is an
$S_b$-metric space and $S_b(u, u, w) = S_b(w, w, u)$ for all $u, w \in \mathcal{H}$. -/
def IsSymmetricSbMetricSpace (s : ℝ) (S_b : H → H → H → ℝ) : Prop :=
  SbMetric.IsSbMetric s S_b ∧ SbMetric.IsSymmetric S_b

/-- Definitional unfolding of `IsSymmetricSbMetricSpace`. -/
lemma isSymmetricSbMetricSpace_def (s : ℝ) (S_b : H → H → H → ℝ) :
    IsSymmetricSbMetricSpace s S_b = (SbMetric.IsSbMetric s S_b ∧ SbMetric.IsSymmetric S_b) := rfl

/-- Unfolding characterization of `IsSymmetricSbMetricSpace`. -/
@[simp, grind =]
lemma isSymmetricSbMetricSpace_iff {s : ℝ} {S_b : H → H → H → ℝ} :
    IsSymmetricSbMetricSpace s S_b ↔ SbMetric.IsSbMetric s S_b ∧ SbMetric.IsSymmetric S_b :=
  Iff.rfl

/-- Extract the underlying `SbMetric.IsSbMetric` from `IsSymmetricSbMetricSpace`. -/
lemma IsSymmetricSbMetricSpace.isSbMetric {s : ℝ} {S_b : H → H → H → ℝ}
    (h : IsSymmetricSbMetricSpace s S_b) : SbMetric.IsSbMetric s S_b := h.1

/-- Extract the underlying `SbMetric.IsSymmetric` from `IsSymmetricSbMetricSpace`. -/
lemma IsSymmetricSbMetricSpace.isSymmetric {s : ℝ} {S_b : H → H → H → ℝ}
    (h : IsSymmetricSbMetricSpace s S_b) : SbMetric.IsSymmetric S_b := h.2

end CoreDefinitions

/-! ### Examples 1.1(i)–(iii) -/

section Examples

/-- Example 1.1(i): $S_b(u, w, v) = s(\lvert u - v \rvert + \lvert w - v \rvert)$ on
$\mathbb{R}$ for $s \ge 1$. -/
def realLinearSbMetric (s : ℝ) (u w v : ℝ) : ℝ :=
  s * (|u - v| + |w - v|)

/-- Definitional unfolding of `realLinearSbMetric`. -/
lemma realLinearSbMetric_def (s u w v : ℝ) :
    realLinearSbMetric s u w v = s * (|u - v| + |w - v|) := rfl

/-- Evaluation of `realLinearSbMetric`. -/
@[simp]
lemma realLinearSbMetric_apply (s u w v : ℝ) :
    realLinearSbMetric s u w v = s * (|u - v| + |w - v|) := rfl

/-- Diagonal evaluation $S_b(u, u, v) = 2 s \lvert u - v \rvert$ for `realLinearSbMetric`. -/
lemma realLinearSbMetric_diag (s u v : ℝ) :
    realLinearSbMetric s u u v = 2 * s * |u - v| := by
  simp only [realLinearSbMetric_apply]
  ring

/-- Example 1.1(i): For every $s \ge 1$, $(\mathbb{R}, S_b, s)$ with
$S_b(u, w, v) = s(\lvert u - v \rvert + \lvert w - v \rvert)$ is a symmetric $S_b$-metric space. -/
theorem example1_i_isSymmetricSbMetric {s : ℝ} (hs : 1 ≤ s) :
    IsSymmetricSbMetricSpace s (realLinearSbMetric s) := by
  have hs0 : 0 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have h1 : SbMetric.IsSMetric (SbMetric.ofBMetric (dist : ℝ → ℝ → ℝ)) :=
    SbMetric.isSMetric_ofDist
  refine ⟨⟨hs, fun u w v ↦ ?_, fun u w v ↦ ?_, fun u w v t ↦ ?_⟩, fun u w ↦ ?_⟩
  · simp only [realLinearSbMetric_apply]
    positivity
  · simp only [realLinearSbMetric_apply, mul_eq_zero, hspos.ne', false_or]
    constructor
    · intro h
      have h1' : |u - v| = 0 := by linarith [abs_nonneg (u - v), abs_nonneg (w - v)]
      have h2' : |w - v| = 0 := by linarith [abs_nonneg (u - v), abs_nonneg (w - v)]
      have huv : u = v := sub_eq_zero.mp (abs_eq_zero.mp h1')
      have hwv : w = v := sub_eq_zero.mp (abs_eq_zero.mp h2')
      exact ⟨huv.trans hwv.symm, hwv⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · have htri := h1.triangle u w v t
    simp only [SbMetric.ofBMetric_apply, Real.dist_eq] at htri
    simp only [realLinearSbMetric_apply]
    have hmul : s * (|u - v| + |w - v|) ≤
        s * ((|u - t| + |u - t|) + (|w - t| + |w - t|) + (|v - t| + |v - t|)) :=
      mul_le_mul_of_nonneg_left htri hs0
    have hsum_nn : 0 ≤ s * (|u - t| + |u - t|) + s * (|w - t| + |w - t|) +
        s * (|v - t| + |v - t|) := by positivity
    calc
      s * (|u - v| + |w - v|)
        ≤ s * (|u - t| + |u - t|) + s * (|w - t| + |w - t|) + s * (|v - t| + |v - t|) := by
          linarith
      _ ≤ s * (s * (|u - t| + |u - t|) + s * (|w - t| + |w - t|) + s * (|v - t| + |v - t|)) :=
          le_mul_of_one_le_left hsum_nn hs
  · simp only [realLinearSbMetric_apply, abs_sub_comm]

/-- Example 1.1(ii): $S_b(u, w, v) = s(\lVert w + v - 2u \rVert + \lVert w - v \rVert)$ on a
normed space $(E, \lVert \cdot \rVert)$ for $s \ge 1$. -/
def normedLinearSbMetric {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (u w v : E) : ℝ :=
  s * (‖w + v - 2 • u‖ + ‖w - v‖)

/-- Definitional unfolding of `normedLinearSbMetric`. -/
lemma normedLinearSbMetric_def {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (u w v : E) :
    normedLinearSbMetric s u w v = s * (‖w + v - 2 • u‖ + ‖w - v‖) := rfl

/-- Evaluation of `normedLinearSbMetric`. -/
@[simp]
lemma normedLinearSbMetric_apply {E : Type*} [SeminormedAddCommGroup E] (s : ℝ) (u w v : E) :
    normedLinearSbMetric s u w v = s * (‖w + v - 2 • u‖ + ‖w - v‖) := rfl

/-- Diagonal evaluation $S_b(u, u, v) = 2 s \lVert u - v \rVert$ for `normedLinearSbMetric`. -/
lemma normedLinearSbMetric_diag {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (u v : E) :
    normedLinearSbMetric s u u v = 2 * s * ‖u - v‖ := by
  simp only [normedLinearSbMetric_apply]
  have h1 : u + v - 2 • u = -(u - v) := by module
  rw [h1, norm_neg]
  ring

/-- Example 1.1(ii): For any normed space $(E, \lVert \cdot \rVert)$ and $s \ge 1$,
$S_b(u, w, v) = s(\lVert w + v - 2u \rVert + \lVert w - v \rVert)$ defines a symmetric
$S_b$-metric space. -/
theorem example1_ii_isSymmetricSbMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 1 ≤ s) :
    IsSymmetricSbMetricSpace s (normedLinearSbMetric s : E → E → E → ℝ) := by
  have hs0 : 0 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  refine ⟨⟨hs, fun u w v ↦ ?_, fun u w v ↦ ?_, fun u w v t ↦ ?_⟩, fun u w ↦ ?_⟩
  · simp only [normedLinearSbMetric_apply]
    positivity
  · simp only [normedLinearSbMetric_apply, mul_eq_zero, hspos.ne', false_or]
    constructor
    · intro h
      have hn1 : ‖w + v - 2 • u‖ = 0 := by
        linarith [norm_nonneg (w + v - 2 • u), norm_nonneg (w - v)]
      have hn2 : ‖w - v‖ = 0 := by linarith [norm_nonneg (w + v - 2 • u), norm_nonneg (w - v)]
      have hwv : w = v := sub_eq_zero.mp (norm_eq_zero.mp hn2)
      have h2u : w + v - 2 • u = 0 := norm_eq_zero.mp hn1
      rw [hwv, two_smul] at h2u
      have huv : u = v := by
        have h' : (v - u) + (v - u) = 0 := by
          calc
            (v - u) + (v - u) = v + v - (u + u) := by abel
            _ = 0 := h2u
        have h'' : (2 : ℝ) • (v - u) = 0 := by
          rw [two_smul]
          exact h'
        have hvu : v - u = 0 := (smul_eq_zero.mp h'').resolve_left (by norm_num)
        exact (sub_eq_zero.mp hvu).symm
      exact ⟨huv.trans hwv.symm, hwv⟩
    · rintro ⟨rfl, rfl⟩
      simp [two_smul]
  · simp only [normedLinearSbMetric_diag, normedLinearSbMetric_apply]
    have id1 : w + v - 2 • u = (w - t) + (v - t) - 2 • (u - t) := by module
    have id2 : w - v = (w - t) - (v - t) := by abel
    have b1 : ‖w + v - 2 • u‖ ≤ ‖w - t‖ + ‖v - t‖ + 2 * ‖u - t‖ := by
      rw [id1]
      calc
        ‖(w - t) + (v - t) - 2 • (u - t)‖
          ≤ ‖(w - t) + (v - t)‖ + ‖2 • (u - t)‖ := norm_sub_le _ _
        _ ≤ (‖w - t‖ + ‖v - t‖) + (‖u - t‖ + ‖u - t‖) := by
          rw [two_smul]
          exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = ‖w - t‖ + ‖v - t‖ + 2 * ‖u - t‖ := by ring
    have b2 : ‖w - v‖ ≤ ‖w - t‖ + ‖v - t‖ := by
      rw [id2]
      exact norm_sub_le _ _
    have htri : ‖w + v - 2 • u‖ + ‖w - v‖ ≤
        2 * ‖u - t‖ + 2 * ‖w - t‖ + 2 * ‖v - t‖ := by linarith
    have hmul : s * (‖w + v - 2 • u‖ + ‖w - v‖) ≤
        2 * s * ‖u - t‖ + 2 * s * ‖w - t‖ + 2 * s * ‖v - t‖ := by
      have h' := mul_le_mul_of_nonneg_left htri hs0
      linarith
    have hsum_nn : 0 ≤ 2 * s * ‖u - t‖ + 2 * s * ‖w - t‖ + 2 * s * ‖v - t‖ := by positivity
    calc
      s * (‖w + v - 2 • u‖ + ‖w - v‖)
        ≤ 2 * s * ‖u - t‖ + 2 * s * ‖w - t‖ + 2 * s * ‖v - t‖ := hmul
      _ ≤ s * (2 * s * ‖u - t‖ + 2 * s * ‖w - t‖ + 2 * s * ‖v - t‖) :=
          le_mul_of_one_le_left hsum_nn hs
  · simp only [normedLinearSbMetric_diag, norm_sub_rev]

/-- Specialization of Example 1.1(ii) to $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
theorem example1_ii_euclidean_isSymmetricSbMetric (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    IsSymmetricSbMetricSpace s
      (normedLinearSbMetric s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) → ℝ) :=
  example1_ii_isSymmetricSbMetric hs

/-- Example 1.1(iii): $S_b(u, w, v) = s(d(u, v) + d(w, v))$ on any metric space $(X, d)$ for
$s \ge 1$. -/
def metricLinearSbMetric {X : Type*} [MetricSpace X] (s : ℝ) (u w v : X) : ℝ :=
  s * SbMetric.ofBMetric (dist : X → X → ℝ) u w v

/-- Definitional unfolding of `metricLinearSbMetric`. -/
lemma metricLinearSbMetric_def {X : Type*} [MetricSpace X] (s : ℝ) (u w v : X) :
    metricLinearSbMetric s u w v = s * (dist u v + dist w v) := rfl

/-- Evaluation of `metricLinearSbMetric`. -/
@[simp]
lemma metricLinearSbMetric_apply {X : Type*} [MetricSpace X] (s : ℝ) (u w v : X) :
    metricLinearSbMetric s u w v = s * (dist u v + dist w v) := rfl

/-- Example 1.1(iii): For any metric space $(X, d)$ and $s \ge 1$,
$S_b(u, w, v) = s(d(u, v) + d(w, v))$ defines a symmetric $S_b$-metric space. -/
theorem example1_iii_isSymmetricSbMetric {X : Type*} [MetricSpace X] {s : ℝ} (hs : 1 ≤ s) :
    IsSymmetricSbMetricSpace s (metricLinearSbMetric s : X → X → X → ℝ) := by
  have hs0 : 0 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have h1 : SbMetric.IsSMetric (SbMetric.ofBMetric (dist : X → X → ℝ)) :=
    SbMetric.isSMetric_ofDist
  refine ⟨⟨hs, fun u w v ↦ ?_, fun u w v ↦ ?_, fun u w v t ↦ ?_⟩, fun u w ↦ ?_⟩
  · simp only [metricLinearSbMetric_apply]
    positivity
  · simp only [metricLinearSbMetric_apply, mul_eq_zero, hspos.ne', false_or]
    constructor
    · intro h
      have hduv : 0 ≤ dist u v := dist_nonneg
      have hdwv : 0 ≤ dist w v := dist_nonneg
      have h1' : dist u v = 0 := by linarith
      have h2' : dist w v = 0 := by linarith
      have huv : u = v := dist_eq_zero.mp h1'
      have hwv : w = v := dist_eq_zero.mp h2'
      exact ⟨huv.trans hwv.symm, hwv⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · have htri := h1.triangle u w v t
    simp only [SbMetric.ofBMetric_apply] at htri
    simp only [metricLinearSbMetric_apply]
    have hmul : s * (dist u v + dist w v) ≤
        s * ((dist u t + dist u t) + (dist w t + dist w t) + (dist v t + dist v t)) :=
      mul_le_mul_of_nonneg_left htri hs0
    have hsum_nn : 0 ≤ s * (dist u t + dist u t) + s * (dist w t + dist w t) +
        s * (dist v t + dist v t) := by positivity
    calc
      s * (dist u v + dist w v)
        ≤ s * (dist u t + dist u t) + s * (dist w t + dist w t) + s * (dist v t + dist v t) := by
          linarith
      _ ≤ s * (s * (dist u t + dist u t) + s * (dist w t + dist w t) +
            s * (dist v t + dist v t)) := le_mul_of_one_le_left hsum_nn hs
  · simp only [metricLinearSbMetric_apply, dist_comm]

end Examples

/-! ### Definitions 1.3–1.5: Balls, Convergence, Completeness, Diameter, and Closedness -/

section MetricTopologyDefs

variable {H : Type*}

/-- Definition 1.3 (open ball): $B_{S_b}(h, \bar{q}) = \{u \in \mathcal{H} :
S_b(h, h, u) < \bar{q}\}$. -/
def openBall (S_b : H → H → H → ℝ) (h : H) (q : ℝ) : Set H :=
  SbMetric.openBall S_b h q

/-- Definitional unfolding of `openBall`. -/
lemma openBall_def (S_b : H → H → H → ℝ) (h : H) (q : ℝ) :
    openBall S_b h q = SbMetric.openBall S_b h q := rfl

/-- Membership criterion for `openBall`. -/
@[simp, grind =]
lemma mem_openBall_iff {S_b : H → H → H → ℝ} {h u : H} {q : ℝ} :
    u ∈ openBall S_b h q ↔ S_b h h u < q := Iff.rfl

/-- Definition 1.3 (closed ball): $B_{S_b}[h, \bar{q}] = \{t \in \mathcal{H} :
S_b(h, h, t) \le \bar{q}\}$. -/
def closedBall (S_b : H → H → H → ℝ) (h : H) (q : ℝ) : Set H :=
  SbMetric.closedBall S_b h q

/-- Definitional unfolding of `closedBall`. -/
lemma closedBall_def (S_b : H → H → H → ℝ) (h : H) (q : ℝ) :
    closedBall S_b h q = SbMetric.closedBall S_b h q := rfl

/-- Membership criterion for `closedBall`. -/
@[simp, grind =]
lemma mem_closedBall_iff {S_b : H → H → H → ℝ} {h t : H} {q : ℝ} :
    t ∈ closedBall S_b h q ↔ S_b h h t ≤ q := Iff.rfl

/-- Definition 1.4(i): $\{h_n\}$ converges to $h$ iff $S_b(h_n, h_n, h) \to 0$ as
$n \to \infty$. -/
def ConvergesTo (S_b : H → H → H → ℝ) (h_seq : ℕ → H) (h : H) : Prop :=
  SbMetric.ConvergesTo S_b h_seq h

/-- Definitional unfolding of `ConvergesTo`. -/
lemma convergesTo_def (S_b : H → H → H → ℝ) (h_seq : ℕ → H) (h : H) :
    ConvergesTo S_b h_seq h = SbMetric.ConvergesTo S_b h_seq h := rfl

/-- Unfolding characterization of `ConvergesTo`. -/
@[simp, grind =]
lemma convergesTo_iff {S_b : H → H → H → ℝ} {h_seq : ℕ → H} {h : H} :
    ConvergesTo S_b h_seq h ↔ SbMetric.ConvergesTo S_b h_seq h := Iff.rfl

/-- Definition 1.4(ii): $\{h_n\}$ is a Cauchy sequence iff $S_b(h_n, h_n, h_m) \to 0$ as
$n, m \to \infty$. -/
def IsCauchySeq (S_b : H → H → H → ℝ) (h_seq : ℕ → H) : Prop :=
  SbMetric.IsCauchySeq S_b h_seq

/-- Definitional unfolding of `IsCauchySeq`. -/
lemma isCauchySeq_def (S_b : H → H → H → ℝ) (h_seq : ℕ → H) :
    IsCauchySeq S_b h_seq = SbMetric.IsCauchySeq S_b h_seq := rfl

/-- Unfolding characterization of `IsCauchySeq`. -/
@[simp, grind =]
lemma isCauchySeq_iff {S_b : H → H → H → ℝ} {h_seq : ℕ → H} :
    IsCauchySeq S_b h_seq ↔ SbMetric.IsCauchySeq S_b h_seq := Iff.rfl

/-- Definition 1.4(iii): $(\mathcal{H}, S_b)$ is complete if every Cauchy sequence converges to a
point in $\mathcal{H}$. -/
def IsComplete (S_b : H → H → H → ℝ) : Prop :=
  SbMetric.IsComplete S_b

/-- Definitional unfolding of `IsComplete`. -/
lemma isComplete_def (S_b : H → H → H → ℝ) :
    IsComplete S_b = SbMetric.IsComplete S_b := rfl

/-- Unfolding characterization of `IsComplete`. -/
@[simp, grind =]
lemma isComplete_iff {S_b : H → H → H → ℝ} :
    IsComplete S_b ↔ SbMetric.IsComplete S_b := Iff.rfl

/-- Definition 1.5: Diameter $D_m(K) = \sup \{S_b(h, u, v) : h, u, v \in K\}$ of a subset
$K \subseteq \mathcal{H}$. -/
noncomputable def diam (S_b : H → H → H → ℝ) (K : Set H) : ℝ :=
  SbMetric.diam S_b K

/-- Definitional unfolding of `diam`. -/
lemma diam_def (S_b : H → H → H → ℝ) (K : Set H) :
    diam S_b K = SbMetric.diam S_b K := rfl

/-- Bounded subset of $(\mathcal{H}, S_b)$ ($D_m(K) < \infty$). -/
def IsBoundedSet (S_b : H → H → H → ℝ) (K : Set H) : Prop :=
  SbMetric.IsBoundedSet S_b K

/-- Definitional unfolding of `IsBoundedSet`. -/
lemma isBoundedSet_def (S_b : H → H → H → ℝ) (K : Set H) :
    IsBoundedSet S_b K = SbMetric.IsBoundedSet S_b K := rfl

/-- Unfolding characterization of `IsBoundedSet`. -/
@[simp, grind =]
lemma isBoundedSet_iff {S_b : H → H → H → ℝ} {K : Set H} :
    IsBoundedSet S_b K ↔ SbMetric.IsBoundedSet S_b K := Iff.rfl

/-- Sequential limit point of $K \subseteq \mathcal{H}$ in $(\mathcal{H}, S_b)$. -/
def IsLimitPoint (S_b : H → H → H → ℝ) (K : Set H) (x : H) : Prop :=
  SbMetric.IsLimitPoint S_b K x

/-- Definitional unfolding of `IsLimitPoint`. -/
lemma isLimitPoint_def (S_b : H → H → H → ℝ) (K : Set H) (x : H) :
    IsLimitPoint S_b K x = SbMetric.IsLimitPoint S_b K x := rfl

/-- Unfolding characterization of `IsLimitPoint`. -/
@[simp, grind =]
lemma isLimitPoint_iff {S_b : H → H → H → ℝ} {K : Set H} {x : H} :
    IsLimitPoint S_b K x ↔ SbMetric.IsLimitPoint S_b K x := Iff.rfl

/-- Closed subset of $(\mathcal{H}, S_b)$: a subset containing all its sequential limit points. -/
def IsClosedSet (S_b : H → H → H → ℝ) (K : Set H) : Prop :=
  SbMetric.IsClosedSet S_b K

/-- Definitional unfolding of `IsClosedSet`. -/
lemma isClosedSet_def (S_b : H → H → H → ℝ) (K : Set H) :
    IsClosedSet S_b K = SbMetric.IsClosedSet S_b K := rfl

/-- Unfolding characterization of `IsClosedSet`. -/
@[simp, grind =]
lemma isClosedSet_iff {S_b : H → H → H → ℝ} {K : Set H} :
    IsClosedSet S_b K ↔ SbMetric.IsClosedSet S_b K := Iff.rfl

/-- Counterexample to the literal $x \in K$ phrasing of Definition 1.5 (`Sb_metric_space.tex`,
line 220): in $(\mathbb{R}, \mathrm{realLinearSbMetric}\ 1)$, the open interval $(0, 1)$ is not
closed because the sequence $x_n = 1 / (n + 2) \in (0, 1)$ converges to $0 \notin (0, 1)$. -/
theorem not_isClosedSet_Ioo_realLinearSbMetric :
    ¬ IsClosedSet (realLinearSbMetric 1) (Set.Ioo (0 : ℝ) 1) := by
  intro hcl
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine hcl 0 ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 2), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [SbMetric.convergesTo_iff]
      have hfn : (fun n : ℕ ↦ realLinearSbMetric 1 (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) 0) =
          fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 2)) := by
        ext n
        rw [realLinearSbMetric_diag, sub_zero,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]
        ring
      rw [hfn]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa using hlim.const_mul 2
  linarith [hmem0.1]

end MetricTopologyDefs

end Papers.arxiv_2303_02619
