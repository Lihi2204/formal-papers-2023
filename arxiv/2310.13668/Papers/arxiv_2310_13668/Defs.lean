module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

/-!
# Transformation Classes, Variance Functionals, and Fréchet Means

This module defines one-sided derivatives and interval trims (`rightDeriv`, `leftDeriv`,
`leftTrim`, `rightTrim`, `interiorInterval`, `semiDerivs`), the transformation classes $\mathcal{S}$
(`IsClassS`) and $\mathcal{S}_0^+$ (`IsClassS0Plus`), specific robust loss functions (Huber,
pseudo-Huber, $\log \cosh$), variance functionals (`varFunctional`), $\tau$-Fréchet means
(`IsTransformedFrechetMean`, `transformedFrechetMeans`, `frechetMeans`, `frechetMedians`), and
canonical bridges to `TauCeti.IsFrechetBarycenter`.

Reference: C. Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4` (Sections 1–2).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Transformation functions and one-sided derivatives -/

/-- Right-hand derivative $\partial_+ f(x)$ at $x$. -/
def rightDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin f (Ioi x) x

/-- Definitional equality for `rightDeriv`. -/
lemma rightDeriv_def (f : ℝ → ℝ) (x : ℝ) :
    rightDeriv f x = derivWithin f (Ioi x) x := by
  rw [rightDeriv]

/-- Left-hand derivative $\partial_- f(x)$ at $x$. -/
def leftDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin f (Iio x) x

/-- Definitional equality for `leftDeriv`. -/
lemma leftDeriv_def (f : ℝ → ℝ) (x : ℝ) :
    leftDeriv f x = derivWithin f (Iio x) x := by
  rw [leftDeriv]

/-- Existence and value predicate for the right-hand derivative at $x$. -/
def HasRightDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  HasDerivWithinAt f d (Ioi x) x

/-- Existence and value predicate for the left-hand derivative at $x$. -/
def HasLeftDerivAt (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  HasDerivWithinAt f d (Iio x) x

lemma hasRightDerivAt_iff {f : ℝ → ℝ} {d x : ℝ} :
    HasRightDerivAt f d x ↔ HasDerivWithinAt f d (Ioi x) x := by
  rw [HasRightDerivAt]

lemma hasLeftDerivAt_iff {f : ℝ → ℝ} {d x : ℝ} :
    HasLeftDerivAt f d x ↔ HasDerivWithinAt f d (Iio x) x := by
  rw [HasLeftDerivAt]

lemma HasRightDerivAt.rightDeriv_eq {f : ℝ → ℝ} {d x : ℝ} (h : HasRightDerivAt f d x) :
    rightDeriv f x = d := by
  rw [rightDeriv_def]
  exact (hasRightDerivAt_iff.1 h).derivWithin (uniqueDiffWithinAt_Ioi x)

lemma HasLeftDerivAt.leftDeriv_eq {f : ℝ → ℝ} {d x : ℝ} (h : HasLeftDerivAt f d x) :
    leftDeriv f x = d := by
  rw [leftDeriv_def]
  exact (hasLeftDerivAt_iff.1 h).derivWithin (uniqueDiffWithinAt_Iio x)

/-- Left-trimmed set $I^\ominus := I \setminus \{\inf I\}$, consisting of points in $I$ with
a strictly smaller element in $I$. -/
def leftTrim (I : Set ℝ) : Set ℝ :=
  {t ∈ I | ∃ s ∈ I, s < t}

/-- Right-trimmed set $I^\oplus := I \setminus \{\sup I\}$, consisting of points in $I$ with
a strictly larger element in $I$. -/
def rightTrim (I : Set ℝ) : Set ℝ :=
  {t ∈ I | ∃ s ∈ I, t < s}

/-- Interior interval $\mathring{I} := I^\ominus \cap I^\oplus$. -/
def interiorInterval (I : Set ℝ) : Set ℝ :=
  leftTrim I ∩ rightTrim I

lemma mem_leftTrim_iff {I : Set ℝ} {t : ℝ} :
    t ∈ leftTrim I ↔ t ∈ I ∧ ∃ s ∈ I, s < t := by
  rw [leftTrim]; rfl

lemma mem_rightTrim_iff {I : Set ℝ} {t : ℝ} :
    t ∈ rightTrim I ↔ t ∈ I ∧ ∃ s ∈ I, t < s := by
  rw [rightTrim]; rfl

lemma mem_interiorInterval_iff {I : Set ℝ} {t : ℝ} :
    t ∈ interiorInterval I ↔ t ∈ leftTrim I ∧ t ∈ rightTrim I := by
  rw [interiorInterval]; rfl

lemma interiorInterval_eq_interior {I : Set ℝ} (hI : Convex ℝ I) :
    interiorInterval I = interior I := by
  ext t
  simp only [mem_interiorInterval_iff, mem_leftTrim_iff, mem_rightTrim_iff,
    mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨⟨ht, s, hs, hst⟩, ⟨_, u, hu, htu⟩⟩
    have hsub : Icc s u ⊆ I := hI.ordConnected.out hs hu
    refine ⟨min (t - s) (u - t), lt_min (sub_pos.2 hst) (sub_pos.2 htu), fun x hx ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    constructor <;> linarith [min_le_left (t - s) (u - t), min_le_right (t - s) (u - t)]
  · rintro ⟨ε, hε, hball⟩
    have ht : t ∈ I := hball (Metric.mem_ball_self hε)
    have h1 : t - ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have h2 : t + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    exact ⟨⟨ht, t - ε / 2, h1, by linarith⟩, ⟨ht, t + ε / 2, h2, by linarith⟩⟩

/-- Interval of subderivatives $\partial^\pm f(t)$ on $I$ (Notation `not:leftright`). -/
def semiDerivs (f : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : Set ℝ := by
  classical
  exact if t ∈ interiorInterval I then
    Icc (min (leftDeriv f t) (rightDeriv f t)) (max (leftDeriv f t) (rightDeriv f t))
  else if t ∈ rightTrim I then
    {rightDeriv f t}
  else if t ∈ leftTrim I then
    {leftDeriv f t}
  else
    ∅

lemma semiDerivs_of_mem_interiorInterval {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ interiorInterval I) :
    semiDerivs f I t =
      Icc (min (leftDeriv f t) (rightDeriv f t)) (max (leftDeriv f t) (rightDeriv f t)) := by
  classical
  rw [semiDerivs]
  split_ifs
  rfl

lemma semiDerivs_of_mem_rightTrim_not_leftTrim {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hr : t ∈ rightTrim I) (hl : t ∉ leftTrim I) :
    semiDerivs f I t = {rightDeriv f t} := by
  classical
  have hi : t ∉ interiorInterval I := fun h ↦ hl (mem_interiorInterval_iff.1 h).1
  rw [semiDerivs]
  split_ifs
  rfl

lemma semiDerivs_of_mem_leftTrim_not_rightTrim {f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hl : t ∈ leftTrim I) (hr : t ∉ rightTrim I) :
    semiDerivs f I t = {leftDeriv f t} := by
  classical
  have hi : t ∉ interiorInterval I := fun h ↦ hr (mem_interiorInterval_iff.1 h).2
  rw [semiDerivs]
  split_ifs
  rfl

/-- The class $\mathcal{S}$ of nondecreasing convex functions $\tau \colon [0, \infty) \to \R$
differentiable on $(0, \infty)$ with concave derivative on $(0, \infty)$. -/
structure IsClassS (τ : ℝ → ℝ) : Prop where
  mono : MonotoneOn τ (Ici 0)
  convex : ConvexOn ℝ (Ici 0) τ
  diff : ∀ x ∈ Ioi 0, DifferentiableAt ℝ τ x
  concaveDeriv : ConcaveOn ℝ (Ioi 0) (deriv τ)

/-- Extension of $\tau'$ to $[0, \infty)$ by $\tau'(0) := \lim_{x \searrow 0} \tau'(x)$. -/
def tauDeriv (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then deriv τ x else limUnder (𝓝[>] 0) (deriv τ)

lemma tauDeriv_of_pos {τ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    tauDeriv τ x = deriv τ x := by
  rw [tauDeriv]
  split_ifs
  rfl

lemma tauDeriv_zero (τ : ℝ → ℝ) :
    tauDeriv τ 0 = limUnder (𝓝[>] 0) (deriv τ) := by
  rw [tauDeriv]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- Right second derivative $\tau'^\oplus(x) := \partial_+ \tau'(x)$. -/
def tauRightSecondDeriv (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  rightDeriv (tauDeriv τ) x

/-- Left second derivative $\tau'^\ominus(x) := \partial_- \tau'(x)$. -/
def tauLeftSecondDeriv (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  leftDeriv (tauDeriv τ) x

lemma tauRightSecondDeriv_def (τ : ℝ → ℝ) (x : ℝ) :
    tauRightSecondDeriv τ x = rightDeriv (tauDeriv τ) x := by
  rw [tauRightSecondDeriv]

lemma tauLeftSecondDeriv_def (τ : ℝ → ℝ) (x : ℝ) :
    tauLeftSecondDeriv τ x = leftDeriv (tauDeriv τ) x := by
  rw [tauLeftSecondDeriv]

/-- Threshold $x_0 := \inf \{x \in (0, \infty) \mid \tau'^\oplus(x) = 0\}$ in $[0, \infty]$,
using `ℝ≥0∞` so the infimum of an empty set is $\infty$. -/
def tauFlatThreshold (τ : ℝ → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x = r ∧ tauRightSecondDeriv τ x = 0}

lemma tauFlatThreshold_def (τ : ℝ → ℝ) :
    tauFlatThreshold τ =
      sInf {r : ℝ≥0∞ | ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x = r ∧ tauRightSecondDeriv τ x = 0} := by
  rw [tauFlatThreshold]

/-- The normalized strictly increasing class $\mathcal{S}_0^+$. -/
structure IsClassS0Plus (τ : ℝ → ℝ) : Prop extends IsClassS τ where
  map_zero : τ 0 = 0
  deriv_pos : ∀ x ∈ Ioi 0, 0 < tauDeriv τ x

/-- The Huber loss $\tau_{\mathsf{h}, \delta}$ (`eq:huber`). -/
def huberLoss (δ x : ℝ) : ℝ :=
  if x ≤ δ then (1 / 2 : ℝ) * x ^ 2 else δ * (x - (1 / 2 : ℝ) * δ)

lemma huberLoss_le {δ x : ℝ} (hx : x ≤ δ) :
    huberLoss δ x = (1 / 2 : ℝ) * x ^ 2 := by
  rw [huberLoss]
  split_ifs
  rfl

lemma huberLoss_gt {δ x : ℝ} (hx : δ < x) :
    huberLoss δ x = δ * (x - (1 / 2 : ℝ) * δ) := by
  rw [huberLoss]
  split_ifs with h
  · exact absurd hx (not_lt_of_ge h)
  · rfl

/-- The pseudo-Huber loss $\tau_{\mathsf{ph}, \delta}$ (`eq:pseudohuber`). -/
def pseudoHuberLoss (δ x : ℝ) : ℝ :=
  δ ^ 2 * (Real.sqrt (1 + x ^ 2 / δ ^ 2) - 1)

lemma pseudoHuberLoss_def (δ x : ℝ) :
    pseudoHuberLoss δ x = δ ^ 2 * (Real.sqrt (1 + x ^ 2 / δ ^ 2) - 1) := by
  rw [pseudoHuberLoss]

/-- The $\log \cosh$ loss $x \mapsto \log(\cosh(x))$. -/
def logCosh (x : ℝ) : ℝ :=
  Real.log (Real.cosh x)

lemma logCosh_def (x : ℝ) : logCosh x = Real.log (Real.cosh x) := by
  rw [logCosh]

/-! ### Variance functionals and transformed Fréchet means -/

section VarianceFunctional

variable {Ω Q : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Q]

/-- The variance functional $q \mapsto \mathbb{E}[\tau(d(Y, q)) - \tau(d(Y, p))]$. -/
def varFunctional (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (p q : Q) : ℝ :=
  ∫ ω, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P

lemma varFunctional_def (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (p q : Q) :
    varFunctional τ P Y p q = ∫ ω, (τ (dist (Y ω) q) - τ (dist (Y ω) p)) ∂P := by
  rw [varFunctional]

/-- Predicate that $m$ is a $\tau$-Fréchet mean of $Y$ with reference point $o$, requiring
well-defined finite variance differences at all $q \in Q$. -/
def IsTransformedFrechetMean (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (o m : Q) : Prop :=
  (∀ q : Q, Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o)) P) ∧
    ∀ q : Q, varFunctional τ P Y o m ≤ varFunctional τ P Y o q

/-- The set of $\tau$-Fréchet means $\arg\min_{q \in Q} \mathbb{E}[\tau(d(Y, q)) - \tau(d(Y, o))]$.
-/
def transformedFrechetMeans (τ : ℝ → ℝ) (P : Measure Ω) (Y : Ω → Q) (o : Q) : Set Q :=
  {m : Q | IsTransformedFrechetMean τ P Y o m}

/-- The set of Fréchet means ($\tau(x) = x^2$). -/
def frechetMeans (P : Measure Ω) (Y : Ω → Q) (o : Q) : Set Q :=
  transformedFrechetMeans (fun x ↦ x ^ 2) P Y o

/-- The set of Fréchet medians ($\tau(x) = x$). -/
def frechetMedians (P : Measure Ω) (Y : Ω → Q) (o : Q) : Set Q :=
  transformedFrechetMeans id P Y o

lemma mem_transformedFrechetMeans_iff {τ : ℝ → ℝ} {P : Measure Ω} {Y : Ω → Q} {o m : Q} :
    m ∈ transformedFrechetMeans τ P Y o ↔ IsTransformedFrechetMean τ P Y o m := by
  rw [transformedFrechetMeans]; rfl

lemma mem_frechetMeans_iff {P : Measure Ω} {Y : Ω → Q} {o m : Q} :
    m ∈ frechetMeans P Y o ↔ IsTransformedFrechetMean (fun x ↦ x ^ 2) P Y o m := by
  rw [frechetMeans, mem_transformedFrechetMeans_iff]

lemma mem_frechetMedians_iff {P : Measure Ω} {Y : Ω → Q} {o m : Q} :
    m ∈ frechetMedians P Y o ↔ IsTransformedFrechetMean id P Y o m := by
  rw [frechetMedians, mem_transformedFrechetMeans_iff]

lemma isTransformedFrechetMean_iff {τ : ℝ → ℝ} {P : Measure Ω} {Y : Ω → Q} {o m : Q} :
    IsTransformedFrechetMean τ P Y o m ↔
      (∀ q : Q, Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o)) P) ∧
        ∀ q : Q, varFunctional τ P Y o m ≤ varFunctional τ P Y o q := by
  rw [IsTransformedFrechetMean]

lemma isTransformedFrechetMean_iff_zero_le {τ : ℝ → ℝ} {P : Measure Ω} {Y : Ω → Q} {o m : Q}
    (hint : ∀ q : Q, Integrable (fun ω ↦ τ (dist (Y ω) q) - τ (dist (Y ω) o)) P) :
    IsTransformedFrechetMean τ P Y o m ↔ ∀ q : Q, 0 ≤ varFunctional τ P Y m q := by
  rw [isTransformedFrechetMean_iff]
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨hint, fun q ↦ ?_⟩⟩
  · have hsub :
        varFunctional τ P Y m q = varFunctional τ P Y o q - varFunctional τ P Y o m := by
      simp only [varFunctional_def]
      rw [← integral_sub (hint q) (hint m)]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      ring
    linarith [h.2 q]
  · have hsub :
        varFunctional τ P Y m q = varFunctional τ P Y o q - varFunctional τ P Y o m := by
      simp only [varFunctional_def]
      rw [← integral_sub (hint q) (hint m)]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      ring
    linarith [h q]

end VarianceFunctional

section FrechetBarycenterBridge

variable {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q}

private lemma measurable_dist_pair (hY : Measurable Y) (q : Q) :
    Measurable fun ω ↦ dist (Y ω) q :=
  (continuous_id.dist continuous_const).measurable.comp hY

/-- Bridge from `frechetMeans` to `TauCeti.frechetBarycenters 2 (P.map Y)` when the
second moment is finite. -/
theorem isTransformedFrechetMean_sq_iff_isFrechetBarycenter_two (hY : Measurable Y)
    {o m : Q} (hL2 : TauCeti.frechetRadius 2 (P.map Y) o ≠ ⊤) :
    IsTransformedFrechetMean (fun x ↦ x ^ 2) P Y o m ↔
      TauCeti.IsFrechetBarycenter 2 (P.map Y) m := by
  have hm_edist : ∀ z : Q, AEMeasurable (fun y ↦ edist z y) (P.map Y) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hL2_all (z : Q) : TauCeti.frechetRadius 2 (P.map Y) z ≠ ⊤ :=
    TauCeti.frechetRadius_ne_top_of_ne_top (by norm_num) (P.map Y) hL2 z
  have hpow_ne_top (z : Q) : TauCeti.frechetPower 2 (P.map Y) z ≠ ⊤ := by
    rw [← TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top (hm_edist z)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hL2_all z)
  have hint_sq (z : Q) : Integrable (fun ω ↦ dist (Y ω) z ^ 2) P := by
    have hpow := hpow_ne_top z
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat] at hpow
    have hlin : ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z ^ 2) ∂P ≠ ⊤ := by
      have hmap :
          ∫⁻ y, edist z y ^ (2 : ℝ) ∂(P.map Y) = ∫⁻ ω, edist z (Y ω) ^ (2 : ℝ) ∂P :=
        lintegral_map ((continuous_const.edist continuous_id).measurable.pow_const (2 : ℝ)) hY
      rw [hmap] at hpow
      have hcon :
          ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z ^ 2) ∂P = ∫⁻ ω, edist z (Y ω) ^ (2 : ℝ) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [edist_comm, edist_dist, ENNReal.ofReal_pow dist_nonneg, ← ENNReal.rpow_natCast]
        norm_cast
      rw [hcon]
      exact hpow
    refine ⟨((measurable_dist_pair hY z).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcon : ∫⁻ ω, ‖dist (Y ω) z ^ 2‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z ^ 2) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hcon]
    exact lt_top_iff_ne_top.2 hlin
  have hint_diff (q : Q) : Integrable (fun ω ↦ dist (Y ω) q ^ 2 - dist (Y ω) o ^ 2) P :=
    (hint_sq q).sub (hint_sq o)
  have htoReal (z : Q) :
      (TauCeti.frechetPower 2 (P.map Y) z).toReal = ∫ ω, dist (Y ω) z ^ 2 ∂P := by
    rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
    have hmap :
        ∫⁻ y, edist z y ^ (2 : ℝ) ∂(P.map Y) = ∫⁻ ω, edist z (Y ω) ^ (2 : ℝ) ∂P :=
      lintegral_map ((continuous_const.edist continuous_id).measurable.pow_const (2 : ℝ)) hY
    rw [hmap]
    have hl :
        ∫⁻ ω, edist z (Y ω) ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z ^ 2) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [edist_comm, edist_dist, ENNReal.ofReal_pow dist_nonneg, ← ENNReal.rpow_natCast]
      norm_cast
    rw [hl, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun ω ↦ sq_nonneg _)
      ((measurable_dist_pair hY z).pow_const 2).aestronglyMeasurable]
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top
    hm_edist, isTransformedFrechetMean_iff]
  refine ⟨fun h ↦ ⟨hL2_all m, fun z ↦ ?_⟩, fun h ↦ ⟨hint_diff, fun z ↦ ?_⟩⟩
  · rw [← ENNReal.toReal_le_toReal (hpow_ne_top m) (hpow_ne_top z), htoReal m, htoReal z]
    have hle := h.2 z
    simp only [varFunctional_def] at hle
    rw [integral_sub (hint_sq m) (hint_sq o), integral_sub (hint_sq z) (hint_sq o)] at hle
    linarith
  · simp only [varFunctional_def]
    rw [integral_sub (hint_sq m) (hint_sq o), integral_sub (hint_sq z) (hint_sq o)]
    have hz := h.2 z
    rw [← ENNReal.toReal_le_toReal (hpow_ne_top m) (hpow_ne_top z), htoReal m, htoReal z] at hz
    linarith

/-- Bridge from `frechetMedians` to `TauCeti.frechetBarycenters 1 (P.map Y)` when the
first moment is finite. -/
theorem isTransformedFrechetMean_id_iff_isFrechetBarycenter_one (hY : Measurable Y)
    {o m : Q} (hL1 : TauCeti.frechetRadius 1 (P.map Y) o ≠ ⊤) :
    IsTransformedFrechetMean id P Y o m ↔
      TauCeti.IsFrechetBarycenter 1 (P.map Y) m := by
  have hm_edist : ∀ z : Q, AEMeasurable (fun y ↦ edist z y) (P.map Y) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hL1_all (z : Q) : TauCeti.frechetRadius 1 (P.map Y) z ≠ ⊤ :=
    TauCeti.frechetRadius_ne_top_of_ne_top le_rfl (P.map Y) hL1 z
  have hpow_ne_top (z : Q) : TauCeti.frechetPower 1 (P.map Y) z ≠ ⊤ := by
    rw [← TauCeti.frechetRadius_rpow_eq_frechetPower one_ne_zero ENNReal.one_ne_top (hm_edist z)]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hL1_all z)
  have hint_d (z : Q) : Integrable (fun ω ↦ dist (Y ω) z) P := by
    have hpow := hpow_ne_top z
    simp only [TauCeti.frechetPower_def, ENNReal.toReal_one, ENNReal.rpow_one] at hpow
    have hmap : ∫⁻ y, edist z y ∂(P.map Y) = ∫⁻ ω, edist z (Y ω) ∂P :=
      lintegral_map (continuous_const.edist continuous_id).measurable hY
    rw [hmap] at hpow
    have hlin : ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z) ∂P ≠ ⊤ := by
      have hcon : ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z) ∂P = ∫⁻ ω, edist z (Y ω) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [edist_comm, edist_dist]
      rw [hcon]
      exact hpow
    refine ⟨(measurable_dist_pair hY z).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcon : ∫⁻ ω, ‖dist (Y ω) z‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg]
    rw [hcon]
    exact lt_top_iff_ne_top.2 hlin
  have hint_diff (q : Q) : Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) o) P :=
    (hint_d q).sub (hint_d o)
  have htoReal (z : Q) :
      (TauCeti.frechetPower 1 (P.map Y) z).toReal = ∫ ω, dist (Y ω) z ∂P := by
    simp only [TauCeti.frechetPower_def, ENNReal.toReal_one, ENNReal.rpow_one]
    have hmap : ∫⁻ y, edist z y ∂(P.map Y) = ∫⁻ ω, edist z (Y ω) ∂P :=
      lintegral_map (continuous_const.edist continuous_id).measurable hY
    rw [hmap]
    have hl : ∫⁻ ω, edist z (Y ω) ∂P = ∫⁻ ω, ENNReal.ofReal (dist (Y ω) z) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [edist_comm, edist_dist]
    rw [hl, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun ω ↦ dist_nonneg)
      (measurable_dist_pair hY z).aestronglyMeasurable]
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le one_ne_zero ENNReal.one_ne_top
    hm_edist, isTransformedFrechetMean_iff]
  refine ⟨fun h ↦ ⟨hL1_all m, fun z ↦ ?_⟩, fun h ↦ ⟨hint_diff, fun z ↦ ?_⟩⟩
  · rw [← ENNReal.toReal_le_toReal (hpow_ne_top m) (hpow_ne_top z), htoReal m, htoReal z]
    have hle := h.2 z
    simp only [varFunctional_def, id_eq] at hle
    rw [integral_sub (hint_d m) (hint_d o), integral_sub (hint_d z) (hint_d o)] at hle
    linarith
  · simp only [varFunctional_def, id_eq]
    rw [integral_sub (hint_d m) (hint_d o), integral_sub (hint_d z) (hint_d o)]
    have hz := h.2 z
    rw [← ENNReal.toReal_le_toReal (hpow_ne_top m) (hpow_ne_top z), htoReal m, htoReal z] at hz
    linarith

end FrechetBarycenterBridge

end

end Papers.arxiv_2310_13668
