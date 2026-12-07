module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On a Dini
   type blow-up condition for nonlinear higher order differential inequalities",
   arXiv:2312.17326v1, https://arxiv.org/abs/2312.17326. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FirstOrderElliptic.Ornstein
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Core Definitions for Higher-Order Differential Inequalities with Dini Blow-Up Conditions

Defines Carathéodory nonlinearities with linear growth bounds, admissible convex non-decreasing
absorption nonlinearities, global weak solutions of the higher-order differential inequality
$$\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge g(|u|) \quad \text{in } \mathbb{R}^n,$$
the upper and lower Dini-type integral conditions, the ball energy functional $E(r)$, the auxiliary
scaling ratio $h(\zeta)$, its dyadic lower envelope $\tilde{h}(\zeta)$, and the descent index set
$\Xi$.

## Main declarations

- `Papers.arxiv_2312_17326.IsCaratheodory`: Carathéodory measurability-continuity condition on
  $a_\alpha : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2312_17326.HasLinearGrowthBound`: uniform linear growth bound
  $|a_\alpha(x, \zeta)| \le A |\zeta|$ for a.e. $x \in \mathbb{R}^n$ and all $\zeta \in \mathbb{R}$.
- `Papers.arxiv_2312_17326.AdmissibleNonlinearity`: non-decreasing, convex, continuous function
  $g : [0, \infty) \to \mathbb{R}$ with $g(\zeta) > 0$ for all $\zeta > 0$.
- `Papers.arxiv_2312_17326.IsGlobalWeakSolution`: global weak solution $u \in L^1_{\mathrm{loc}}$
  with $g(|u|) \in L^1_{\mathrm{loc}}$ satisfying the distributional inequality against all
  non-negative test functions $\varphi \in C_0^\infty(\mathbb{R}^n)$.
- `Papers.arxiv_2312_17326.DiniUpperCondition`: convergence condition
  $\int_1^\infty g^{-1/m}(\zeta) \zeta^{1/m - 1} \, d\zeta < \infty$.
- `Papers.arxiv_2312_17326.DiniLowerBlowupCondition`: divergence condition
  $\int_0^1 g(r) r^{-1 - n/(n-m)} \, dr = \infty$.
- `Papers.arxiv_2312_17326.ballEnergy`: ball energy $E(r) = \int_{B_r} g(|u|) \, dx$.

## Source correspondence

- `main.tex`, Section 1 (equations (1.1) and (1.2)), Section 2 (equations (2.1) and (2.2)), and
  Section 3 ($E(r)$, $h$, $\tilde{h}$, $\Xi$).
- Target source version: `arXiv:2312.17326v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Real Topology

namespace Papers.arxiv_2312_17326

/-! ### Section 1: Nonlinearity Hypotheses and Global Weak Solutions -/

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` is Carathéodory if `x ↦ f x ζ` is
measurable for every `ζ : ℝ` and `ζ ↦ f x ζ` is continuous for almost every `x`. -/
@[expose] def IsCaratheodory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ ζ : ℝ, Measurable fun x ↦ f x ζ) ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Continuous fun ζ ↦ f x ζ)

theorem isCaratheodory_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsCaratheodory f ↔
      (∀ ζ : ℝ, Measurable fun x ↦ f x ζ) ∧
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Continuous fun ζ ↦ f x ζ) :=
  Iff.rfl

/-- Composing a Carathéodory function `f` with an a.e. strongly measurable function `u` produces an
a.e. strongly measurable function `x ↦ f x (u x)`. -/
theorem IsCaratheodory.aestronglyMeasurable_comp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : IsCaratheodory f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (fun x ↦ f x (u x))
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let approxSeq : ℕ → SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id univ 0 (mem_univ 0)
  have hmeas_approx : ∀ k : ℕ, Measurable fun x ↦ f x (approxSeq k (hu.mk u x)) := by
    intro k
    classical
    have heq : (fun x ↦ f x (approxSeq k (hu.mk u x))) =
        fun x ↦ ∑ c ∈ (approxSeq k).range,
          Set.indicator ((hu.mk u) ⁻¹' ((approxSeq k) ⁻¹' {c})) (fun y ↦ f y c) x := by
      ext x
      rw [Finset.sum_eq_single (approxSeq k (hu.mk u x))]
      · simp
      · intro c _ hc
        simp only [Set.indicator_apply, mem_preimage, mem_singleton_iff]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self _ _) hnot
    rw [heq]
    refine Finset.measurable_sum _ fun c _ ↦ ?_
    refine (hf.1 c).indicator ?_
    exact hu.measurable_mk ((approxSeq k).measurableSet_preimage {c})
  have htend : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ f x (approxSeq k (hu.mk u x))) atTop (𝓝 (f x (u x))) := by
    filter_upwards [hf.2, hu.ae_eq_mk] with x hx_cont hx_eq
    rw [hx_eq]
    refine (hx_cont.tendsto (hu.mk u x)).comp ?_
    exact SimpleFunc.tendsto_approxOn hu.measurable_mk (mem_univ (0 : ℝ)) (by simp)
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hmeas_approx k).aestronglyMeasurable)
    htend

/-- Uniform linear growth bound `|a α x ζ| ≤ A * |ζ|` for a.e. `x ∈ ℝⁿ` and all `ζ : ℝ`, with
constant `A > 0`. -/
@[expose] def HasLinearGrowthBound {n m : ℕ} (A : ℝ)
    (a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 < A ∧ ∀ α : TauCeti.MultiIndex n m,
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ ζ : ℝ, |a α x ζ| ≤ A * |ζ|

theorem hasLinearGrowthBound_def {n m : ℕ} (A : ℝ)
    (a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    HasLinearGrowthBound A a ↔
      0 < A ∧ ∀ α : TauCeti.MultiIndex n m,
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ ζ : ℝ, |a α x ζ| ≤ A * |ζ| :=
  Iff.rfl

/-- An absorption nonlinearity `g : ℝ → ℝ` is admissible if it is non-decreasing, convex, and
continuous on `[0, ∞)` and strictly positive on `(0, ∞)`. -/
@[expose] def AdmissibleNonlinearity (g : ℝ → ℝ) : Prop :=
  MonotoneOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧ ContinuousOn g (Ici 0) ∧
    ∀ ζ : ℝ, 0 < ζ → 0 < g ζ

theorem admissibleNonlinearity_def (g : ℝ → ℝ) :
    AdmissibleNonlinearity g ↔
      MonotoneOn g (Ici 0) ∧ ConvexOn ℝ (Ici 0) g ∧ ContinuousOn g (Ici 0) ∧
        ∀ ζ : ℝ, 0 < ζ → 0 < g ζ :=
  Iff.rfl

namespace AdmissibleNonlinearity

/-- Strict positivity of `g ζ` for `0 < ζ`. -/
theorem pos_of_pos {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < g ζ :=
  hg.2.2.2 ζ hζ

/-- Non-negativity of `g 0`, deduced from convexity and positivity on `(0, ∞)`. -/
theorem zero_nonneg {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) : 0 ≤ g 0 := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun t : ℝ ↦ g t) (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg.2.2.1 0 (le_rfl : (0 : ℝ) ≤ 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g t < 0 := hlim.eventually (gt_mem_nhds hlt)
  obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact not_lt.mpr (hg.pos_of_pos ht_pos).le ht_neg

/-- Non-negativity of `g ζ` for all `0 ≤ ζ`. -/
theorem nonneg_of_nonneg {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    0 ≤ g ζ := by
  rcases eq_or_lt_of_le hζ with rfl | hpos
  · exact hg.zero_nonneg
  · exact (hg.pos_of_pos hpos).le

/-- Non-negativity of `g |t|` for all `t : ℝ`. -/
theorem nonneg_abs {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) (t : ℝ) : 0 ≤ g |t| :=
  hg.nonneg_of_nonneg (abs_nonneg t)

/-- Monotonicity of `g` on `[0, ∞)`. -/
theorem mono {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : g x ≤ g y :=
  hg.1 hx (hx.trans hxy) hxy

/-- Measurability of `g` on `[0, ∞)` (and hence of `x ↦ g |u x|` for measurable `u`). -/
theorem aestronglyMeasurable_comp_abs {n : ℕ} {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (fun x ↦ g |u x|)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  let gExt : ℝ → ℝ := fun t ↦ if 0 ≤ t then g t else g 0
  have hgExt_mono : Monotone gExt := by
    intro a b hab
    dsimp only [gExt]
    split_ifs with ha hb hb
    · exact hg.mono ha hab
    · linarith
    · exact hg.mono le_rfl hb
    · exact le_rfl
  have heq : (fun x ↦ g |u x|) = fun x ↦ gExt |u x| := by
    ext x
    simp [gExt, abs_nonneg]
  rw [heq]
  exact hgExt_mono.measurable.comp_aemeasurable hu.norm.aemeasurable |>.aestronglyMeasurable

end AdmissibleNonlinearity

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` is a global weak solution of
`∑_{|α| = m} ∂^α a_α(x, u) ≥ g(|u|)` in `ℝⁿ` if `u ∈ L¹_loc(ℝⁿ)`, `g(|u|) ∈ L¹_loc(ℝⁿ)`, and
for every non-negative test function `φ ∈ C_0^∞(ℝⁿ)`,
`∫ x, g |u x| * φ x ≤ ∫ x, ∑_{|α| = m} (-1)^m a_α(x, u(x)) ∂^α φ(x)`. -/
@[expose] def IsGlobalWeakSolution {n : ℕ} (m : ℕ)
    (a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
    LocallyIntegrable (fun x ↦ g |u x|) volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ φ x) →
        ∫ x, g |u x| * φ x ∂volume ≤
          ∫ x, (∑ α : TauCeti.MultiIndex n m,
            (-1 : ℝ) ^ m * a α x (u x) * TauCeti.iteratedPartialDeriv α.1 φ x) ∂volume

theorem isGlobalWeakSolution_def {n : ℕ} (m : ℕ)
    (a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGlobalWeakSolution m a g u ↔
      LocallyIntegrable u volume ∧
        LocallyIntegrable (fun x ↦ g |u x|) volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ φ x) →
            ∫ x, g |u x| * φ x ∂volume ≤
              ∫ x, (∑ α : TauCeti.MultiIndex n m,
                (-1 : ℝ) ^ m * a α x (u x) * TauCeti.iteratedPartialDeriv α.1 φ x) ∂volume :=
  Iff.rfl

/-- A global weak solution is trivial if it vanishes Lebesgue-almost everywhere on `ℝⁿ`. -/
@[expose] def IsTrivialSolution {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] 0

theorem isTrivialSolution_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTrivialSolution u ↔ u =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] 0 :=
  Iff.rfl

/-! ### Section 2: Dini-Type Integral Conditions -/

/-- Upper Keller–Osserman-type integral condition:
`∫_1^∞ g^{-1/m}(ζ) ζ^{1/m - 1} dζ < ∞`. -/
@[expose] def DiniUpperCondition (m : ℕ) (g : ℝ → ℝ) : Prop :=
  IntegrableOn (fun ζ : ℝ ↦ (g ζ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)) (Ioi 1) volume

theorem diniUpperCondition_def (m : ℕ) (g : ℝ → ℝ) :
    DiniUpperCondition m g ↔
      IntegrableOn (fun ζ : ℝ ↦ (g ζ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)) (Ioi 1) volume :=
  Iff.rfl

/-- Lower Dini-type blow-up condition:
`∫_0^1 g(r) / r^{1 + n / (n - m)} dr = ∞`. -/
@[expose] def DiniLowerBlowupCondition (m n : ℕ) (g : ℝ → ℝ) : Prop :=
  ¬ IntegrableOn (fun r : ℝ ↦ g r / r ^ (1 + (n : ℝ) / (n - m))) (Ioc 0 1) volume

theorem diniLowerBlowupCondition_def (m n : ℕ) (g : ℝ → ℝ) :
    DiniLowerBlowupCondition m n g ↔
      ¬ IntegrableOn (fun r : ℝ ↦ g r / r ^ (1 + (n : ℝ) / (n - m))) (Ioc 0 1) volume :=
  Iff.rfl

/-! ### Section 3: Ball Energy, Scaling Ratio, and Dyadic Descent Set -/

/-- Ball energy `E(r) = ∫_{B_r} g(|u|) dx` for `r > 0`. -/
@[expose] def ballEnergy {n : ℕ} (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g |u x| ∂volume

theorem ballEnergy_def {n : ℕ} (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    ballEnergy g u r = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g |u x| ∂volume :=
  rfl

/-- `ballEnergy g u r` is non-negative when `g` is an admissible nonlinearity. -/
theorem ballEnergy_nonneg {n : ℕ} {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    0 ≤ ballEnergy g u r :=
  setIntegral_nonneg measurableSet_ball fun x _ ↦ hg.nonneg_abs (u x)

/-- `ballEnergy g u` is non-decreasing in the radius `r`. -/
theorem ballEnergy_mono {n : ℕ} {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable (fun x ↦ g |u x|) volume)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballEnergy g u r₁ ≤ ballEnergy g u r₂ := by
  refine setIntegral_mono_set ?_ ?_ (ae_of_all _ fun x hx ↦ Metric.ball_subset_ball hr hx)
  · exact (hu.integrableOn_isCompact (isCompact_closedBall 0 r₂)).mono_set
      Metric.ball_subset_closedBall
  · exact ae_of_all _ fun x ↦ hg.nonneg_abs (u x)

/-- Difference of ball energies equals the integral over the spherical shell `B_{r₂} \ B_{r₁}`. -/
theorem ballEnergy_sub {n : ℕ} {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable (fun x ↦ g |u x|) volume) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballEnergy g u r₂ - ballEnergy g u r₁ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁, g |u x| ∂volume := by
  have hint₂ : IntegrableOn (fun x ↦ g |u x|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) volume :=
    (hu.integrableOn_isCompact (isCompact_closedBall 0 r₂)).mono_set Metric.ball_subset_closedBall
  rw [ballEnergy_def, ballEnergy_def,
    ← setIntegral_sdiff measurableSet_ball hint₂ (Metric.ball_subset_ball hr)]

/-- If `ballEnergy g u r = 0` for all `r > 0`, then `u` is trivial (`u = 0` a.e.). -/
theorem isTrivialSolution_of_ballEnergy_eq_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : AdmissibleNonlinearity g) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable (fun x ↦ g |u x|) volume)
    (hE : ∀ r : ℝ, 0 < r → ballEnergy g u r = 0) :
    IsTrivialSolution u := by
  rw [isTrivialSolution_def]
  have hae : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) → u x = 0 := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hint : IntegrableOn (fun x ↦ g |u x|)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) volume :=
      (hu.integrableOn_isCompact (isCompact_closedBall 0 ((k : ℝ) + 1))).mono_set
        Metric.ball_subset_closedBall
    have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ hg.nonneg_abs (u x)) hint).mp (hE ((k : ℝ) + 1) hkpos)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball] at hzero
    filter_upwards [hzero] with x hx hmem
    simp only [Pi.zero_apply] at hx
    by_contra hux
    exact (hg.pos_of_pos (abs_pos.mpr hux)).ne' (hx hmem)
  filter_upwards [ae_all_iff.mpr hae] with x hx
  simp only [Pi.zero_apply]
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (by simp only [Metric.mem_ball, dist_zero_right]; linarith)

/-- Contrapositive: if `u` is not trivial, there exists `r₀ > 0` with `0 < ballEnergy g u r₀`. -/
theorem exists_pos_ballEnergy_of_not_trivial {n : ℕ} {g : ℝ → ℝ}
    (hg : AdmissibleNonlinearity g) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrable (fun x ↦ g |u x|) volume)
    (hnt : ¬ IsTrivialSolution u) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ 0 < ballEnergy g u r₀ := by
  by_contra hall
  push Not at hall
  refine hnt (isTrivialSolution_of_ballEnergy_eq_zero hg hu fun r hr ↦ ?_)
  exact le_antisymm (hall r hr) (ballEnergy_nonneg hg u r)

/-- Auxiliary scaling ratio `h(ζ) = g(ζ) / ζ^{n / (n - m)}`. -/
@[expose] def auxRatio (m n : ℕ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  g ζ / ζ ^ ((n : ℝ) / (n - m))

theorem auxRatio_def (m n : ℕ) (g : ℝ → ℝ) (ζ : ℝ) :
    auxRatio m n g ζ = g ζ / ζ ^ ((n : ℝ) / (n - m)) :=
  rfl

/-- Dyadic lower envelope `h̃(ζ) = inf_{(ζ, 2^{n - m} ζ)} h`. -/
@[expose] def lowerEnvelopeRatio (m n : ℕ) (g : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  sInf (auxRatio m n g '' Ioo ζ ((2 : ℝ) ^ (n - m) * ζ))

theorem lowerEnvelopeRatio_def (m n : ℕ) (g : ℝ → ℝ) (ζ : ℝ) :
    lowerEnvelopeRatio m n g ζ = sInf (auxRatio m n g '' Ioo ζ ((2 : ℝ) ^ (n - m) * ζ)) :=
  rfl

/-- Dyadic descent index set `Ξ = {j ∈ ℕ | E(r_{j+1}) / r_{j+1}^{n-m} < E(r_j) / r_j^{n-m}}` where
`r_j = 2^j r₀`. -/
@[expose] def descentIndices {n : ℕ} (m : ℕ) (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (r₀ : ℝ) : Set ℕ :=
  {j : ℕ |
    ballEnergy g u ((2 : ℝ) ^ (j + 1) * r₀) / ((2 : ℝ) ^ (j + 1) * r₀) ^ (n - m) <
      ballEnergy g u ((2 : ℝ) ^ j * r₀) / ((2 : ℝ) ^ j * r₀) ^ (n - m)}

theorem descentIndices_def {n : ℕ} (m : ℕ) (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (r₀ : ℝ) :
    descentIndices m g u r₀ =
      {j : ℕ |
        ballEnergy g u ((2 : ℝ) ^ (j + 1) * r₀) / ((2 : ℝ) ^ (j + 1) * r₀) ^ (n - m) <
          ballEnergy g u ((2 : ℝ) ^ j * r₀) / ((2 : ℝ) ^ j * r₀) ^ (n - m)} :=
  rfl

end Papers.arxiv_2312_17326
