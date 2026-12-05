module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Ochal, Wiktor Prządka, Mircea Sofonea,
   and Domingo A. Tarzia, "Modelling, Analysis and Numerical Simulation of a Spring-Rods System
   with Unilateral Constraints", arXiv:2309.04365 (v1), https://arxiv.org/abs/2309.04365.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2309_04365.Spaces
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Mechanical Contact Model, Variational Operators, and Integration-by-Parts Derivation

This file builds on `Papers.arxiv_2309_04365.Spaces` to formalize the nonlinear constitutive and
spring assumptions, the Riesz-represented variational operators and unilateral constraint set,
smooth `C¹` lifts into `V₁` and `V₂`, the strong Problem `𝒫`, the variational inequality Problem
`𝒫_V`, and the rigorous integration-by-parts derivation of `𝒫_V` from `C¹` solutions of `𝒫` in
Sections 3 and 4 of Anna Ochal, Wiktor Prządka, Mircea Sofonea, and Domingo A. Tarzia, *Modelling,
Analysis and Numerical Simulation of a Spring-Rods System with Unilateral Constraints*
(`arXiv:2309.04365v1`).

## Main declarations

* `Papers.arxiv_2309_04365.IsElasticityLawOn`, `Papers.arxiv_2309_04365.IsSpringLaw`:
  Carathéodory strong monotonicity and Lipschitz hypotheses on the rod elasticity laws and the
  nonlinear spring law, with Nemytskii `L²` composition `IsElasticityLawOn.memLp_comp` and
  natural-length equilibrium `IsSpringLaw.apply_two_mul_eq_zero`.
* `Papers.arxiv_2309_04365.springLength`, `Papers.arxiv_2309_04365.admissibleSet`,
  `Papers.arxiv_2309_04365.elasticityOp`, `Papers.arxiv_2309_04365.springFunctional`,
  `Papers.arxiv_2309_04365.bodyForceElem`:
  the current spring length `θ`, closed convex unilateral constraint set `K`, Riesz-represented
  elasticity operator `A`, spring functional `j`, and body-force element `f`.
* `Papers.arxiv_2309_04365.LeftPinnedH1.ofContDiffOn`,
  `Papers.arxiv_2309_04365.RightPinnedH1.ofContDiffOn`:
  lifts of classical `C¹` displacements on `[a, c]` and `[c, b]` into `LeftPinnedH1` and
  `RightPinnedH1`.
* `Papers.arxiv_2309_04365.IsStrongContactSol`,
  `Papers.arxiv_2309_04365.IsSpringRodsVariationalSol`,
  `Papers.arxiv_2309_04365.left_rod_ibp_eq`, `Papers.arxiv_2309_04365.right_rod_ibp_eq`,
  `Papers.arxiv_2309_04365.contact_boundary_ineq`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_of_isStrongContactSol`:
  strong formulation of Problem `𝒫`, variational inequality formulation `𝒫_V`, rod integration-by-
  parts identities, contact boundary inequality, and derivation of `𝒫_V` from `𝒫`.

## Source correspondence

* Section 3, equations `(2.1)`–`(2.4)`:
  `Papers.arxiv_2309_04365.IsStrongContactSol`.
* Section 4, assumptions `\label{F1}`, `\label{fc}`:
  `Papers.arxiv_2309_04365.IsElasticityLawOn`, `Papers.arxiv_2309_04365.IsSpringLaw`.
* Section 4, variational ingredients `\label{tm}`,
  `\label{fm}`: `Papers.arxiv_2309_04365.springLength`,
  `Papers.arxiv_2309_04365.admissibleSet`, `Papers.arxiv_2309_04365.elasticityOp`,
  `Papers.arxiv_2309_04365.springFunctional`, `Papers.arxiv_2309_04365.bodyForceElem`.
* Section 4, integration-by-parts identities `\label{xx}`, contact boundary
  inequality `\label{yx}`, and Problem `𝒫_V`:
  `Papers.arxiv_2309_04365.left_rod_ibp_eq`, `Papers.arxiv_2309_04365.right_rod_ibp_eq`,
  `Papers.arxiv_2309_04365.contact_boundary_ineq`,
  `Papers.arxiv_2309_04365.IsSpringRodsVariationalSol`,
  `Papers.arxiv_2309_04365.isSpringRodsVariationalSol_of_isStrongContactSol`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_04365

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace

/-! ### Constitutive and spring assumptions `\eqref{F1}`, `\eqref{F2}`, `\eqref{pc}` -/

/-- Carathéodory elasticity operator hypotheses `\eqref{F1}` / `\eqref{F2}` on an open interval
`(a, c)`: `m > 0`, `M > 0`, measurability in `x`, `m`-strong monotonicity, `M`-Lipschitz
continuity in strain, and zero rest stress `F(x, 0) = 0` almost everywhere. -/
def IsElasticityLawOn (a c m M : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  0 < m ∧ 0 < M ∧
    (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ F x r) (volume.restrict (Ioo a c))) ∧
    (∀ᵐ x ∂volume.restrict (Ioo a c), ∀ r s : ℝ, m * (r - s) ^ 2 ≤ (F x r - F x s) * (r - s)) ∧
    (∀ᵐ x ∂volume.restrict (Ioo a c), ∀ r s : ℝ, |F x r - F x s| ≤ M * |r - s|) ∧
    (∀ᵐ x ∂volume.restrict (Ioo a c), F x 0 = 0)

theorem isElasticityLawOn_def (a c m M : ℝ) (F : ℝ → ℝ → ℝ) :
    IsElasticityLawOn a c m M F =
      (0 < m ∧ 0 < M ∧
        (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ F x r) (volume.restrict (Ioo a c))) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c),
          ∀ r s : ℝ, m * (r - s) ^ 2 ≤ (F x r - F x s) * (r - s)) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c), ∀ r s : ℝ, |F x r - F x s| ≤ M * |r - s|) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c), F x 0 = 0)) := rfl

@[simp, grind =]
theorem isElasticityLawOn_iff (a c m M : ℝ) (F : ℝ → ℝ → ℝ) :
    IsElasticityLawOn a c m M F ↔
      0 < m ∧ 0 < M ∧
        (∀ r : ℝ, AEStronglyMeasurable (fun x ↦ F x r) (volume.restrict (Ioo a c))) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c),
          ∀ r s : ℝ, m * (r - s) ^ 2 ≤ (F x r - F x s) * (r - s)) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c), ∀ r s : ℝ, |F x r - F x s| ≤ M * |r - s|) ∧
        (∀ᵐ x ∂volume.restrict (Ioo a c), F x 0 = 0) := Iff.rfl

/-- Under `IsElasticityLawOn a c m M F`, almost everywhere `|F(x, r)| ≤ M |r|`. -/
theorem IsElasticityLawOn.ae_abs_le {a c m M : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : IsElasticityLawOn a c m M F) :
    ∀ᵐ x ∂volume.restrict (Ioo a c), ∀ r : ℝ, |F x r| ≤ M * |r| := by
  rcases hF with ⟨_, _, _, _, hLip, h0⟩
  filter_upwards [hLip, h0] with x hxLip hx0 r
  simpa [hx0] using hxLip r 0

/-- Nemytskii `L²` composition property: if `F` satisfies `IsElasticityLawOn a c m M F` and
`g ∈ L²(a, c)`, then `x ↦ F(x, g(x))` belongs to `L²(a, c)`. -/
theorem IsElasticityLawOn.memLp_comp {a c m M : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : IsElasticityLawOn a c m M F) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a c))) :
    MemLp (fun x ↦ F x (g x)) 2 (volume.restrict (Ioo a c)) := by
  rcases hF with ⟨_, hM, hmeas, _, hLip, h0⟩
  have hcont : ∀ᵐ x ∂volume.restrict (Ioo a c), ContinuousAt (F x) (g x) := by
    filter_upwards [hLip] with x hxLip
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM.le⟩) fun r s ↦ ?_).continuous.continuousAt
    change |F x r - F x s| ≤ M * |r - s|
    exact hxLip r s
  have haesm : AEStronglyMeasurable (fun x ↦ F x (g x)) (volume.restrict (Ioo a c)) :=
    hg.aestronglyMeasurable.apply_of_forall_of_continuousAt hmeas hcont
  refine (hg.norm.const_mul M).mono' haesm ?_
  filter_upwards [hLip, h0] with x hxLip hx0
  have hbound : |F x (g x)| ≤ M * |g x| := by simpa [hx0] using hxLip (g x) 0
  simpa only [Real.norm_eq_abs] using hbound

/-- Nonlinear elastic spring reaction assumptions `\eqref{pc}`: `L_p > 0`, `L_p`-Lipschitz
continuity on `ℝ`, positive compressive reaction `p(r) > 0` for `r < 2l`, and negative tensile
reaction `p(r) < 0` for `r > 2l`. -/
def IsSpringLaw (l L_p : ℝ) (p : ℝ → ℝ) : Prop :=
  0 < L_p ∧
    (∀ r₁ r₂ : ℝ, |p r₁ - p r₂| ≤ L_p * |r₁ - r₂|) ∧
    (∀ r : ℝ, r < 2 * l → 0 < p r) ∧
    (∀ r : ℝ, 2 * l < r → p r < 0)

theorem isSpringLaw_def (l L_p : ℝ) (p : ℝ → ℝ) :
    IsSpringLaw l L_p p =
      (0 < L_p ∧
        (∀ r₁ r₂ : ℝ, |p r₁ - p r₂| ≤ L_p * |r₁ - r₂|) ∧
        (∀ r : ℝ, r < 2 * l → 0 < p r) ∧
        (∀ r : ℝ, 2 * l < r → p r < 0)) := rfl

@[simp, grind =]
theorem isSpringLaw_iff (l L_p : ℝ) (p : ℝ → ℝ) :
    IsSpringLaw l L_p p ↔
      0 < L_p ∧
        (∀ r₁ r₂ : ℝ, |p r₁ - p r₂| ≤ L_p * |r₁ - r₂|) ∧
        (∀ r : ℝ, r < 2 * l → 0 < p r) ∧
        (∀ r : ℝ, 2 * l < r → p r < 0) := Iff.rfl

/-- Every spring law satisfying `IsSpringLaw` is continuous on `ℝ`. -/
theorem IsSpringLaw.continuous {l L_p : ℝ} {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p) :
    Continuous p := by
  rcases hp with ⟨hLp, hLip, _, _⟩
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L_p, hLp.le⟩) fun r₁ r₂ ↦ ?_).continuous
  change |p r₁ - p r₂| ≤ L_p * |r₁ - r₂|
  exact hLip r₁ r₂

/-- At the natural spring length `r = 2l`, continuity and opposite signs force `p(2l) = 0`. -/
theorem IsSpringLaw.apply_two_mul_eq_zero {l L_p : ℝ} {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p) :
    p (2 * l) = 0 := by
  have hcont := hp.continuous
  rcases hp with ⟨_, _, hlt, hgt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ r in nhds (2 * l), p r < 0 :=
      (hcont.tendsto (2 * l)) (Iio_mem_nhds hneg)
    rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    have hr : 2 * l - ε / 2 ∈ Metric.ball (2 * l) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
      convert this using 2
      ring
    exact (hlt (2 * l - ε / 2) (by linarith)).not_gt (hball hr)
  · have hev : ∀ᶠ r in nhds (2 * l), 0 < p r :=
      (hcont.tendsto (2 * l)) (Ioi_mem_nhds hpos)
    rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    have hr : 2 * l + ε / 2 ∈ Metric.ball (2 * l) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
      convert this using 2
      ring
    exact (hgt (2 * l + ε / 2) (by linarith)).not_gt (hball hr)

/-! ### Variational objects `\eqref{tm}`–`\eqref{fm}` -/

/-- Current deformed length `θ(v) = 2l - v₁(-l) + v₂(l)` of the spring (`\eqref{tm}`). -/
def springLength {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (v : SpringRodsSpace a b l ha hb) : ℝ :=
  2 * l - rightEndEval ha (WithLp.ofLp v).1 + leftEndEval hb (WithLp.ofLp v).2

theorem springLength_def {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (v : SpringRodsSpace a b l ha hb) :
    springLength ha hb v =
      2 * l - rightEndEval ha (WithLp.ofLp v).1 + leftEndEval hb (WithLp.ofLp v).2 := rfl

@[simp, grind =]
theorem springLength_zero {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    springLength ha hb 0 = 2 * l := by
  simp [springLength_def]

@[simp, grind =]
theorem springLength_mkPair {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (v₁ : LeftPinnedH1 a (-l) ha) (v₂ : RightPinnedH1 l b hb) :
    springLength ha hb (mkPair v₁ v₂) = 2 * l - rightEndEval ha v₁ + leftEndEval hb v₂ := rfl

/-- Difference of spring lengths cancels the natural length `2l`:
`θ(u) - θ(v) = -(u₁(-l) - v₁(-l)) + (u₂(l) - v₂(l))`. -/
theorem springLength_sub_eq {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) :
    springLength ha hb u - springLength ha hb v =
      -(rightEndEval ha ((WithLp.ofLp u).1 - (WithLp.ofLp v).1)) +
        leftEndEval hb ((WithLp.ofLp u).2 - (WithLp.ofLp v).2) := by
  simp only [springLength_def, rightEndEval_sub, leftEndEval_sub]
  ring

/-- The spring length functional `θ : V → ℝ` is continuous. -/
theorem continuous_springLength {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    Continuous (springLength ha hb) := by
  have h1 : Continuous (fun v : SpringRodsSpace a b l ha hb ↦ rightEndEval ha (WithLp.ofLp v).1) :=
    ((rightEndEvalCLM ha).comp
      (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb))).continuous
  have h2 : Continuous (fun v : SpringRodsSpace a b l ha hb ↦ leftEndEval hb (WithLp.ofLp v).2) :=
    ((leftEndEvalCLM hb).comp
      (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb))).continuous
  exact (continuous_const.sub h1).add h2

/-- Componentwise Lipschitz estimate for `θ`:
`|θ(u) - θ(v)| ≤ √L (‖u₁ - v₁‖_{V₁} + ‖u₂ - v₂‖_{V₂})`. -/
theorem abs_springLength_sub_le_add {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) :
    |springLength ha hb u - springLength ha hb v| ≤
      Real.sqrt (maxRodLength a b l) *
        (‖(WithLp.ofLp u).1 - (WithLp.ofLp v).1‖ +
          ‖(WithLp.ofLp u).2 - (WithLp.ofLp v).2‖) := by
  rw [springLength_sub_eq]
  set d₁ := (WithLp.ofLp u).1 - (WithLp.ofLp v).1
  set d₂ := (WithLp.ofLp u).2 - (WithLp.ofLp v).2
  have htri : |-(rightEndEval ha d₁) + leftEndEval hb d₂| ≤
      |rightEndEval ha d₁| + |leftEndEval hb d₂| := by
    have h0 := abs_add_le (-(rightEndEval ha d₁)) (leftEndEval hb d₂)
    rwa [abs_neg] at h0
  have h1 := abs_rightEndEval_le_maxRodLength (b := b) ha d₁
  have h2 := abs_leftEndEval_le_maxRodLength (a := a) hb d₂
  linarith

/-- Product-norm Lipschitz estimate `|θ(u) - θ(v)| ≤ √(2L) ‖u - v‖_V` matching `\eqref{jab}`. -/
theorem abs_springLength_sub_le {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) :
    |springLength ha hb u - springLength ha hb v| ≤
      Real.sqrt (2 * maxRodLength a b l) * ‖u - v‖ := by
  have hadd := abs_springLength_sub_le_add ha hb u v
  have hcs := norm_fst_add_norm_snd_le_sqrt_two_mul_norm ha hb (u - v)
  have hL : 0 ≤ maxRodLength a b l := (maxRodLength_pos ha).le
  calc |springLength ha hb u - springLength ha hb v|
      ≤ Real.sqrt (maxRodLength a b l) *
          (‖(WithLp.ofLp (u - v)).1‖ + ‖(WithLp.ofLp (u - v)).2‖) := hadd
    _ ≤ Real.sqrt (maxRodLength a b l) * (Real.sqrt 2 * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * maxRodLength a b l) * ‖u - v‖ := by
        rw [← mul_assoc, mul_comm (Real.sqrt (maxRodLength a b l)) (Real.sqrt 2),
          ← Real.sqrt_mul (by positivity)]

/-- Sharp product-norm Lipschitz estimate `|θ(u) - θ(v)| ≤ √(L₁ + L₂) ‖u - v‖_V`. -/
theorem abs_springLength_sub_le_sqrt_sum {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) :
    |springLength ha hb u - springLength ha hb v| ≤
      Real.sqrt (firstRodLength a l + secondRodLength b l) * ‖u - v‖ := by
  rw [springLength_sub_eq]
  set d₁ := (WithLp.ofLp (u - v)).1
  set d₂ := (WithLp.ofLp (u - v)).2
  have htri : |-(rightEndEval ha d₁) + leftEndEval hb d₂| ≤
      |rightEndEval ha d₁| + |leftEndEval hb d₂| := by
    have h0 := abs_add_le (-(rightEndEval ha d₁)) (leftEndEval hb d₂)
    rwa [abs_neg] at h0
  have h1 := abs_rightEndEval_le ha d₁
  have h2 := abs_leftEndEval_le hb d₂
  have hL₁ : 0 ≤ firstRodLength a l := (firstRodLength_pos ha).le
  have hL₂ : 0 ≤ secondRodLength b l := (secondRodLength_pos hb).le
  have hcs : (Real.sqrt (firstRodLength a l) * ‖d₁‖ +
      Real.sqrt (secondRodLength b l) * ‖d₂‖) ^ 2 ≤
      (Real.sqrt (firstRodLength a l + secondRodLength b l) * ‖u - v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg hL₁ hL₂), norm_springRodsSpace_sq_eq ha hb (u - v)]
    have hdiff : 0 ≤ (Real.sqrt (firstRodLength a l) * ‖d₂‖ -
        Real.sqrt (secondRodLength b l) * ‖d₁‖) ^ 2 := sq_nonneg _
    have hsq1 : Real.sqrt (firstRodLength a l) ^ 2 = firstRodLength a l := Real.sq_sqrt hL₁
    have hsq2 : Real.sqrt (secondRodLength b l) ^ 2 = secondRodLength b l := Real.sq_sqrt hL₂
    nlinarith
  have hnn : 0 ≤ Real.sqrt (firstRodLength a l + secondRodLength b l) * ‖u - v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hle := nonneg_le_nonneg_of_sq_le_sq hnn (by simpa [sq] using hcs)
  exact htri.trans ((add_le_add h1 h2).trans hle)

/-- Admissible displacement constraint set `K = {v ∈ V : θ(v) ≥ 0}` preventing interpenetration of
the two rod ends (`\eqref{Km}`). -/
def admissibleSet {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    Set (SpringRodsSpace a b l ha hb) :=
  {v | 0 ≤ springLength ha hb v}

theorem admissibleSet_def {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    admissibleSet ha hb = {v | 0 ≤ springLength ha hb v} := rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (v : SpringRodsSpace a b l ha hb) :
    v ∈ admissibleSet ha hb ↔ 0 ≤ springLength ha hb v := Iff.rfl

/-- When `0 ≤ l`, the undeformed reference state `0` belongs to `K`. -/
theorem zero_mem_admissibleSet {a b l : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 ≤ l) :
    (0 : SpringRodsSpace a b l ha hb) ∈ admissibleSet ha hb := by
  rw [mem_admissibleSet_iff, springLength_zero]
  linarith

/-- When `0 ≤ l`, the admissible constraint set `K` is nonempty. -/
theorem admissibleSet_nonempty {a b l : ℝ} (ha : a < -l) (hb : l < b) (hl : 0 ≤ l) :
    (admissibleSet ha hb).Nonempty :=
  ⟨0, zero_mem_admissibleSet ha hb hl⟩

/-- The admissible set `K` is closed in `V`. -/
theorem isClosed_admissibleSet {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    IsClosed (admissibleSet ha hb) :=
  isClosed_le continuous_const (continuous_springLength ha hb)

/-- The admissible set `K` is convex in `V`. -/
theorem convex_admissibleSet {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    Convex ℝ (admissibleSet ha hb) := by
  intro u hu v hv r s hr hs hrs
  rw [mem_admissibleSet_iff] at hu hv ⊢
  have haff : springLength ha hb (r • u + s • v) =
      r * springLength ha hb u + s * springLength ha hb v := by
    simp only [springLength_def, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, rightEndEval_add, rightEndEval_smul, leftEndEval_add,
      leftEndEval_smul]
    calc 2 * l - (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
          (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2)
        = (r + s) * (2 * l) -
            (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
            (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2) := by
          rw [hrs, one_mul]
      _ = r * (2 * l - rightEndEval ha (WithLp.ofLp u).1 + leftEndEval hb (WithLp.ofLp u).2) +
          s * (2 * l - rightEndEval ha (WithLp.ofLp v).1 + leftEndEval hb (WithLp.ofLp v).2) := by
          ring
  rw [haff]
  exact add_nonneg (mul_nonneg hr hu) (mul_nonneg hs hv)

/-- Nonlinear elasticity operator `A : V → V` defined via Riesz representation (`\eqref{Am}`). -/
def elasticityOp {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (u : SpringRodsSpace a b l ha hb) :
    SpringRodsSpace a b l ha hb :=
  let σ₁Lp := (hF₁.memLp_comp (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p))).toLp _
  let σ₂Lp := (hF₂.memLp_comp (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p))).toLp _
  let L₁ : StrongDual ℝ (LeftPinnedH1 a (-l) ha) :=
    (InnerProductSpace.toDual ℝ (LeftPinnedH1 a (-l) ha))
      ((LeftPinnedH1.gradientEquivLp ha).symm σ₁Lp)
  let L₂ : StrongDual ℝ (RightPinnedH1 l b hb) :=
    (InnerProductSpace.toDual ℝ (RightPinnedH1 l b hb))
      ((RightPinnedH1.gradientEquivLp hb).symm σ₂Lp)
  let Φ : StrongDual ℝ (SpringRodsSpace a b l ha hb) :=
    L₁.comp (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)) +
      L₂.comp (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb))
  (InnerProductSpace.toDual ℝ (SpringRodsSpace a b l ha hb)).symm Φ

/-- Riesz representation identity `\eqref{Am}` characterizing `(Au, v)_V`. -/
theorem inner_elasticityOp_eq {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)
    (u v : SpringRodsSpace a b l ha hb) :
    ⟪elasticityOp ha hb hF₁ hF₂ u, v⟫_ℝ =
      (∫ x in Ioo a (-l),
        F₁ x (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x) *
          TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x) +
      (∫ x in Ioo l b,
        F₂ x (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x) *
          TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x) := by
  rw [elasticityOp, InnerProductSpace.toDual_symm_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, InnerProductSpace.toDual_apply_apply]
  rw [LeftPinnedH1.inner_eq_lp_inner, RightPinnedH1.inner_eq_lp_inner,
    LeftPinnedH1.gradient_gradientEquivLp_symm, RightPinnedH1.gradient_gradientEquivLp_symm,
    L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [(hF₁.memLp_comp
      (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p))).coeFn_toLp] with x hx
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hx]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [(hF₂.memLp_comp
      (Lp.memLp (TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p))).coeFn_toLp] with x hx
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hx]
    rfl

/-- Spring coupling functional `j(u, v) = -p(θ(u)) θ(v)` (`\eqref{jm}`). -/
def springFunctional {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (u v : SpringRodsSpace a b l ha hb) : ℝ :=
  -p (springLength ha hb u) * springLength ha hb v

theorem springFunctional_def {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (u v : SpringRodsSpace a b l ha hb) :
    springFunctional ha hb p u v = -p (springLength ha hb u) * springLength ha hb v := rfl

@[simp, grind =]
theorem springFunctional_apply {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (u v : SpringRodsSpace a b l ha hb) :
    springFunctional ha hb p u v = -p (springLength ha hb u) * springLength ha hb v := rfl

/-- Increment identity `j(u, v) - j(u, u) = p(θ(u)) (θ(u) - θ(v))`. -/
theorem springFunctional_sub_self {a b l : ℝ} (ha : a < -l) (hb : l < b) (p : ℝ → ℝ)
    (u v : SpringRodsSpace a b l ha hb) :
    springFunctional ha hb p u v - springFunctional ha hb p u u =
      p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) := by
  simp only [springFunctional_apply]
  ring

/-- Riesz-represented body-force element `f ∈ V` associated to `f₁ ∈ L²(a, -l)` and `f₂ ∈ L²(l, b)`
(`\eqref{fm}`). -/
def bodyForceElem {a b l : ℝ} (ha : a < -l) (hb : l < b) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    SpringRodsSpace a b l ha hb :=
  let L₁ : StrongDual ℝ (LeftPinnedH1 a (-l) ha) :=
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (Ioo a (-l))))) (hf₁.toLp f₁)).comp
      (LeftPinnedH1.valueCLM ha)
  let L₂ : StrongDual ℝ (RightPinnedH1 l b hb) :=
    ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (Ioo l b)))) (hf₂.toLp f₂)).comp
      (RightPinnedH1.valueCLM hb)
  let Φ : StrongDual ℝ (SpringRodsSpace a b l ha hb) :=
    L₁.comp (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)) +
      L₂.comp (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb))
  (InnerProductSpace.toDual ℝ (SpringRodsSpace a b l ha hb)).symm Φ

/-- Riesz representation identity `\eqref{fm}` characterizing `(f, v)_V` via Sobolev values. -/
theorem inner_bodyForceElem_eq {a b l : ℝ} (ha : a < -l) (hb : l < b) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (v : SpringRodsSpace a b l ha hb) :
    ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ =
      (∫ x in Ioo a (-l), f₁ x * TauCeti.W1p.value (WithLp.ofLp v).1.toW1p x) +
      (∫ x in Ioo l b, f₂ x * TauCeti.W1p.value (WithLp.ofLp v).2.toW1p x) := by
  rw [bodyForceElem, InnerProductSpace.toDual_symm_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, LeftPinnedH1.valueCLM_apply,
    RightPinnedH1.valueCLM_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp] with x hx
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hx]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [real_inner_comm, RCLike.inner_apply, conj_trivial, hx]
    rfl

/-- Representative form of `(f, v)_V` in terms of the continuous representatives on `[a, -l]` and
`[l, b]` expressed as interval integrals. -/
theorem inner_bodyForceElem_eq_rep {a b l : ℝ} (ha : a < -l) (hb : l < b) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (v : SpringRodsSpace a b l ha hb) :
    ⟪bodyForceElem ha hb hf₁ hf₂, v⟫_ℝ =
      (∫ x in a..(-l),
        f₁ x * LeftPinnedH1.rep ha (WithLp.ofLp v).1 (projIcc a (-l) ha.le x)) +
      (∫ x in l..b,
        f₂ x * RightPinnedH1.rep hb (WithLp.ofLp v).2 (projIcc l b hb.le x)) := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo a (-l), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo l b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  rw [inner_bodyForceElem_eq ha hb hf₁ hf₂ v,
    intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL ha (WithLp.ofLp v).1.toW1p]
      with x hx
    rw [hx, LeftPinnedH1.rep_def]
  · refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hb (WithLp.ofLp v).2.toW1p]
      with x hx
    rw [hx, RightPinnedH1.rep_def]

/-! ### Smooth (`C¹`) lifts into `LeftPinnedH1` and `RightPinnedH1` -/

section SmoothLifts

local instance (α β : ℝ) : IsFiniteMeasure (volume.restrict
    ((⟨Ioo α β, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Every `C¹` function `u` on `[α, β]` is represented by an element of `H¹(α, β)` whose continuous
representative on `[α, β]` agrees pointwise with `u` and whose weak gradient agrees almost
everywhere on `(α, β)` with `deriv u`. -/
theorem exists_w1p_of_contDiffOn_Icc {α β : ℝ} (hαβ : α < β) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc α β)) :
    ∃ U : TauCeti.W1p volume ⟨Ioo α β, isOpen_Ioo⟩ 2,
      (∀ t : Icc α β, TauCeti.W1p.intervalRepresentativeL hαβ U t = u t.val) ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict (Ioo α β)] deriv u := by
  have hd_cont : ContinuousOn (derivWithin u (Icc α β)) (Icc α β) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hαβ) le_rfl
  obtain ⟨F, hF_cont, hF_deriv, hF_sub⟩ :=
    TauCeti.intervalIntegral.exists_continuous_primitive_Icc hd_cont
  let uExt : ℝ → ℝ := fun x ↦ u α + (F x - F α)
  have huExt_cont : Continuous uExt := (hF_cont.sub continuous_const).const_add (u α)
  have huExt_eq : EqOn uExt u (Icc α β) := by
    intro x hx
    have hdiff_on : ∀ y ∈ Ioo α x, DifferentiableAt ℝ u y := by
      intro y hy
      have hyIoo : y ∈ Ioo α β := ⟨hy.1, hy.2.trans_le hx.2⟩
      exact (hu.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hyIoo.1 hyIoo.2)
    have hderiv_eq : EqOn (deriv u) (derivWithin u (Icc α β)) (Ioo α x) := by
      intro y hy
      have hyIoo : y ∈ Ioo α β := ⟨hy.1, hy.2.trans_le hx.2⟩
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hyIoo.1 hyIoo.2)).symm
    have hint : IntervalIntegrable (deriv u) volume α x := by
      have hintW : IntervalIntegrable (derivWithin u (Icc α β)) volume α x :=
        (hd_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1] at hintW ⊢
      exact hintW.congr_fun hderiv_eq.symm measurableSet_Ioo
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hu.continuousOn.mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ (hdiff_on y hy).hasDerivAt) hint
    have hftc2 : ∫ z in α..x, derivWithin u (Icc α β) z = ∫ z in α..x, deriv u z := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hderiv_eq.symm
    have hF_inc := hF_sub α (left_mem_Icc.2 hαβ.le) x hx
    dsimp only [uExt]
    linarith
  have huExt_deriv_Ioo : ∀ x ∈ Ioo α β, HasDerivAt uExt (deriv u x) x := by
    intro x hx
    have hd1 := (hF_deriv x (Ioo_subset_Icc_self hx)).sub_const (F α)
    have hd2 := hd1.const_add (u α)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hd2
    exact hd2
  have hwLine : TauCeti.HasWeakLineDerivOn volume ⟨Ioo α β, isOpen_Ioo⟩ uExt (deriv u) 1 := by
    have hloc1 : LocallyIntegrableOn uExt (Ioo α β) volume :=
      huExt_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo
    have hd_ae : derivWithin u (Icc α β) =ᵐ[volume.restrict (Ioo α β)] deriv u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have hloc2 : LocallyIntegrableOn (deriv u) (Ioo α β) volume :=
      ((hd_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo).congr hd_ae
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 fun x hx ↦ ?_
    simpa using (huExt_deriv_Ioo x hx).hasFDerivAt.hasLineDerivAt 1
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have hwF : TauCeti.HasWeakFDerivOn volume ⟨Ioo α β, isOpen_Ioo⟩
      uExt (fun x ↦ innerSL ℝ (deriv u x)) := by
    refine b1.hasWeakFDerivOn_of_forall hwLine.locallyIntegrableOn fun _ ↦ ?_
    simpa [b1] using hwLine
  have hvExt : MemLp uExt 2 (volume.restrict (Ioo α β)) :=
    huExt_cont.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd_mem : MemLp (deriv u) 2 (volume.restrict (Ioo α β)) := by
    have hm0 : MemLp (derivWithin u (Icc α β)) 2 (volume.restrict (Ioo α β)) :=
      hd_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    refine hm0.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hD : MemLp (fun x ↦ innerSL ℝ (deriv u x)) 2 (volume.restrict (Ioo α β)) :=
    hd_mem.of_le ((innerSL ℝ (E := ℝ)).continuous.comp_aestronglyMeasurable
      hd_mem.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvExt hD hwF
  let uMap : C(Icc α β, ℝ) := ⟨fun t ↦ u t.val, hu.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hαβ U = uMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hαβ U uMap).2
    filter_upwards [hU_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hαβ.le (Ioo_subset_Icc_self hmem)]
    exact ht.trans (huExt_eq (Ioo_subset_Icc_self hmem))
  refine ⟨U, fun t ↦ congrArg (fun f : C(Icc α β, ℝ) ↦ f t) hrep, ?_⟩
  filter_upwards [hU_grad] with t ht
  rw [ht]
  exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2
    (ContinuousLinearMap.ext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply])

/-- Lift a `C¹` function `u₁` on `[a, c]` satisfying `u₁ a = 0` to `LeftPinnedH1 a c hac`. -/
def LeftPinnedH1.ofContDiffOn {a c : ℝ} (hac : a < c) {u₁ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a c)) (ha0 : u₁ a = 0) : LeftPinnedH1 a c hac :=
  ⟨(exists_w1p_of_contDiffOn_Icc hac hu₁).choose, by
    rw [mem_leftPinnedSubmodule_iff, (exists_w1p_of_contDiffOn_Icc hac hu₁).choose_spec.1]
    exact ha0⟩

@[simp]
theorem LeftPinnedH1.rep_ofContDiffOn {a c : ℝ} (hac : a < c) {u₁ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a c)) (ha0 : u₁ a = 0) (t : Icc a c) :
    LeftPinnedH1.rep hac (LeftPinnedH1.ofContDiffOn hac hu₁ ha0) t = u₁ t.val :=
  (exists_w1p_of_contDiffOn_Icc hac hu₁).choose_spec.1 t

/-- The Sobolev value of `LeftPinnedH1.ofContDiffOn` agrees almost everywhere on `(a, c)` with
`u₁`. -/
theorem LeftPinnedH1.value_ofContDiffOn_ae {a c : ℝ} (hac : a < c) {u₁ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a c)) (ha0 : u₁ a = 0) :
    TauCeti.W1p.value (LeftPinnedH1.ofContDiffOn hac hu₁ ha0).toW1p =ᵐ[volume.restrict (Ioo a c)]
      u₁ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hac
      (LeftPinnedH1.ofContDiffOn hac hu₁ ha0).toW1p,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hx, projIcc_of_mem hac.le (Ioo_subset_Icc_self hmem), ← LeftPinnedH1.rep_def]
  exact LeftPinnedH1.rep_ofContDiffOn hac hu₁ ha0 ⟨x, Ioo_subset_Icc_self hmem⟩

/-- The weak gradient of `LeftPinnedH1.ofContDiffOn` agrees almost everywhere on `(a, c)` with
`deriv u₁`. -/
theorem LeftPinnedH1.gradient_ofContDiffOn_ae {a c : ℝ} (hac : a < c) {u₁ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a c)) (ha0 : u₁ a = 0) :
    TauCeti.W1p.gradient (LeftPinnedH1.ofContDiffOn hac hu₁ ha0).toW1p =ᵐ[volume.restrict (Ioo a c)]
      deriv u₁ :=
  (exists_w1p_of_contDiffOn_Icc hac hu₁).choose_spec.2

@[simp]
theorem LeftPinnedH1.rightEndEval_ofContDiffOn {a c : ℝ} (hac : a < c) {u₁ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a c)) (ha0 : u₁ a = 0) :
    rightEndEval hac (LeftPinnedH1.ofContDiffOn hac hu₁ ha0) = u₁ c :=
  LeftPinnedH1.rep_ofContDiffOn hac hu₁ ha0 ⟨c, right_mem_Icc.2 hac.le⟩

/-- Lift a `C¹` function `u₂` on `[c, b]` satisfying `u₂ b = 0` to `RightPinnedH1 c b hcb`. -/
def RightPinnedH1.ofContDiffOn {c b : ℝ} (hcb : c < b) {u₂ : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc c b)) (hb0 : u₂ b = 0) : RightPinnedH1 c b hcb :=
  ⟨(exists_w1p_of_contDiffOn_Icc hcb hu₂).choose, by
    rw [mem_rightPinnedSubmodule_iff, (exists_w1p_of_contDiffOn_Icc hcb hu₂).choose_spec.1]
    exact hb0⟩

@[simp]
theorem RightPinnedH1.rep_ofContDiffOn {c b : ℝ} (hcb : c < b) {u₂ : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc c b)) (hb0 : u₂ b = 0) (t : Icc c b) :
    RightPinnedH1.rep hcb (RightPinnedH1.ofContDiffOn hcb hu₂ hb0) t = u₂ t.val :=
  (exists_w1p_of_contDiffOn_Icc hcb hu₂).choose_spec.1 t

/-- The Sobolev value of `RightPinnedH1.ofContDiffOn` agrees almost everywhere on `(c, b)` with
`u₂`. -/
theorem RightPinnedH1.value_ofContDiffOn_ae {c b : ℝ} (hcb : c < b) {u₂ : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc c b)) (hb0 : u₂ b = 0) :
    TauCeti.W1p.value (RightPinnedH1.ofContDiffOn hcb hu₂ hb0).toW1p =ᵐ[volume.restrict (Ioo c b)]
      u₂ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hcb
      (RightPinnedH1.ofContDiffOn hcb hu₂ hb0).toW1p,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hx, projIcc_of_mem hcb.le (Ioo_subset_Icc_self hmem), ← RightPinnedH1.rep_def]
  exact RightPinnedH1.rep_ofContDiffOn hcb hu₂ hb0 ⟨x, Ioo_subset_Icc_self hmem⟩

/-- The weak gradient of `RightPinnedH1.ofContDiffOn` agrees almost everywhere on `(c, b)` with
`deriv u₂`. -/
theorem RightPinnedH1.gradient_ofContDiffOn_ae {c b : ℝ} (hcb : c < b) {u₂ : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc c b)) (hb0 : u₂ b = 0) :
    TauCeti.W1p.gradient
        (RightPinnedH1.ofContDiffOn hcb hu₂ hb0).toW1p =ᵐ[volume.restrict (Ioo c b)]
      deriv u₂ :=
  (exists_w1p_of_contDiffOn_Icc hcb hu₂).choose_spec.2

@[simp]
theorem RightPinnedH1.leftEndEval_ofContDiffOn {c b : ℝ} (hcb : c < b) {u₂ : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc c b)) (hb0 : u₂ b = 0) :
    leftEndEval hcb (RightPinnedH1.ofContDiffOn hcb hu₂ hb0) = u₂ c :=
  RightPinnedH1.rep_ofContDiffOn hcb hu₂ hb0 ⟨c, left_mem_Icc.2 hcb.le⟩

end SmoothLifts

/-! ### Strong Problem `𝒫`, variational Problem `𝒫_V`, and integration-by-parts derivation -/

/-- Strong equilibrium and unilateral contact boundary conditions `\eqref{2.1}`–`\eqref{2.4}` for
Problem `𝒫` on `[a, -l]` and `[l, b]`. -/
def IsStrongContactSol (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
  (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
  (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
  (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
  u₁ a = 0 ∧
  u₂ b = 0 ∧
  u₁ (-l) - u₂ l ≤ 2 * l ∧
  (u₁ (-l) - u₂ l < 2 * l →
    σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
  (u₁ (-l) - u₂ l = 2 * l → σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p 0)

theorem isStrongContactSol_def (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ =
      ((∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧
      u₂ b = 0 ∧
      u₁ (-l) - u₂ l ≤ 2 * l ∧
      (u₁ (-l) - u₂ l < 2 * l →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (u₁ (-l) - u₂ l = 2 * l → σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p 0)) := rfl

@[simp, grind =]
theorem isStrongContactSol_iff (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ ↔
      (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧
      u₂ b = 0 ∧
      u₁ (-l) - u₂ l ≤ 2 * l ∧
      (u₁ (-l) - u₂ l < 2 * l →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (u₁ (-l) - u₂ l = 2 * l → σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p 0) := Iff.rfl

/-- Variational inequality Problem `𝒫_V` (`\eqref{vari}`): find `u ∈ K` such that
`(f, v - u)_V ≤ (Au, v - u)_V + j(u, v) - j(u, u)` for all `v ∈ K`. -/
def IsSpringRodsVariationalSol {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  u ∈ admissibleSet ha hb ∧
    ∀ v ∈ admissibleSet ha hb,
      ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ ≤
        ⟪elasticityOp ha hb hF₁ hF₂ u, v - u⟫_ℝ +
          springFunctional ha hb p u v - springFunctional ha hb p u u

theorem isSpringRodsVariationalSol_def {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u =
      (u ∈ admissibleSet ha hb ∧
        ∀ v ∈ admissibleSet ha hb,
          ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ ≤
            ⟪elasticityOp ha hb hF₁ hF₂ u, v - u⟫_ℝ +
              springFunctional ha hb p u v - springFunctional ha hb p u u) := rfl

@[simp, grind =]
theorem isSpringRodsVariationalSol_iff {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ↔
      u ∈ admissibleSet ha hb ∧
        ∀ v ∈ admissibleSet ha hb,
          ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ ≤
            ⟪elasticityOp ha hb hF₁ hF₂ u, v - u⟫_ℝ +
              springFunctional ha hb p u v - springFunctional ha hb p u u := Iff.rfl

/-- Integration-by-parts helper for a `C¹` stress field `σ` on `[α, β]` paired against an
`H¹(α, β)` displacement increment `w`. -/
private theorem ibp_contDiffOn_stress_w1p {α β : ℝ} (hαβ : α < β) {σ f : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc α β))
    (heq : ∀ x ∈ Ioo α β, deriv σ x + f x = 0)
    (w : TauCeti.W1p volume ⟨Ioo α β, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo α β, σ x * TauCeti.W1p.gradient w x =
      (∫ x in Ioo α β, f x * TauCeti.W1p.value w x) +
        σ β * TauCeti.W1p.intervalRepresentativeL hαβ w ⟨β, right_mem_Icc.2 hαβ.le⟩ -
        σ α * TauCeti.W1p.intervalRepresentativeL hαβ w ⟨α, left_mem_Icc.2 hαβ.le⟩ := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo α β, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  obtain ⟨S, hS_rep, hS_grad⟩ := exists_w1p_of_contDiffOn_Icc hαβ hσ
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hαβ S w
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
    hS_rep ⟨α, left_mem_Icc.2 hαβ.le⟩, hS_rep ⟨β, right_mem_Icc.2 hαβ.le⟩] at hibp
  have hLHS : (∫ x in α..β,
      TauCeti.W1p.intervalRepresentativeL hαβ S (projIcc α β hαβ.le x) *
        TauCeti.W1p.gradient w x) =
      ∫ x in Ioo α β, σ x * TauCeti.W1p.gradient w x := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [projIcc_of_mem hαβ.le (Ioo_subset_Icc_self hx), hS_rep ⟨x, Ioo_subset_Icc_self hx⟩]
  have hRHS : (∫ x in α..β,
      TauCeti.W1p.gradient S x *
        TauCeti.W1p.intervalRepresentativeL hαβ w (projIcc α β hαβ.le x)) =
      -∫ x in Ioo α β, f x * TauCeti.W1p.value w x := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hS_grad, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hαβ w,
      ae_restrict_mem measurableSet_Ioo] with x hxS hxw hxmem
    have hdf : deriv σ x = -f x := eq_neg_of_add_eq_zero_left (heq x hxmem)
    rw [hxS, hdf, hxw]
    ring
  rw [hLHS, hRHS] at hibp
  linarith

/-- Left-rod integration-by-parts identity `\eqref{xx}`: for `σ₁ ∈ C¹([a, -l])` satisfying
`σ₁' + f₁ = 0` on `(a, -l)` and any `u₁, v₁ ∈ V₁`,
`∫_a^{-l} σ₁ (v₁' - u₁') dx = ∫_a^{-l} f₁ (v₁ - u₁) dx + σ₁(-l) (v₁(-l) - u₁(-l))`. -/
theorem left_rod_ibp_eq {a l : ℝ} (ha : a < -l) {σ₁ f₁ : ℝ → ℝ}
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l)))
    (heq₁ : ∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0)
    (u₁ v₁ : LeftPinnedH1 a (-l) ha) :
    ∫ x in Ioo a (-l),
      σ₁ x * TauCeti.W1p.gradient (v₁ - u₁).toW1p x =
      (∫ x in Ioo a (-l), f₁ x * TauCeti.W1p.value (v₁ - u₁).toW1p x) +
        σ₁ (-l) * (rightEndEval ha v₁ - rightEndEval ha u₁) := by
  have h := ibp_contDiffOn_stress_w1p ha hσ₁ heq₁ (v₁ - u₁).toW1p
  have ha0 : TauCeti.W1p.intervalRepresentativeL ha (v₁ - u₁).toW1p ⟨a, left_mem_Icc.2 ha.le⟩ =
      0 := leftEnd_eq_zero ha (v₁ - u₁)
  have hml : TauCeti.W1p.intervalRepresentativeL ha (v₁ - u₁).toW1p
      ⟨-l, right_mem_Icc.2 ha.le⟩ = rightEndEval ha v₁ - rightEndEval ha u₁ := by
    rw [← rightEndEval_sub]
    rfl
  rw [ha0, hml, mul_zero, sub_zero] at h
  exact h

/-- Right-rod integration-by-parts identity `\eqref{xxn}`: for `σ₂ ∈ C¹([l, b])` satisfying
`σ₂' + f₂ = 0` on `(l, b)` and any `u₂, v₂ ∈ V₂`,
`∫_l^b σ₂ (v₂' - u₂') dx = ∫_l^b f₂ (v₂ - u₂) dx - σ₂(l) (v₂(l) - u₂(l))`. -/
theorem right_rod_ibp_eq {b l : ℝ} (hb : l < b) {σ₂ f₂ : ℝ → ℝ}
    (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (heq₂ : ∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0)
    (u₂ v₂ : RightPinnedH1 l b hb) :
    ∫ x in Ioo l b,
      σ₂ x * TauCeti.W1p.gradient (v₂ - u₂).toW1p x =
      (∫ x in Ioo l b, f₂ x * TauCeti.W1p.value (v₂ - u₂).toW1p x) -
        σ₂ l * (leftEndEval hb v₂ - leftEndEval hb u₂) := by
  have h := ibp_contDiffOn_stress_w1p hb hσ₂ heq₂ (v₂ - u₂).toW1p
  have hb0 : TauCeti.W1p.intervalRepresentativeL hb (v₂ - u₂).toW1p ⟨b, right_mem_Icc.2 hb.le⟩ =
      0 := rightEnd_eq_zero hb (v₂ - u₂)
  have hl : TauCeti.W1p.intervalRepresentativeL hb (v₂ - u₂).toW1p
      ⟨l, left_mem_Icc.2 hb.le⟩ = leftEndEval hb v₂ - leftEndEval hb u₂ := by
    rw [← leftEndEval_sub]
    rfl
  rw [hb0, hl, mul_zero, add_zero] at h
  linarith

/-- Unilateral contact boundary inequality `\eqref{yx}`: under any unilateral contact condition at
threshold `θ₀` (with `θ₀ = 0` for `\eqref{2.4}`, `θ₀ = 2l` for `\eqref{2.4b}`, etc.) where
`θ(u) ≥ θ₀`, `θ(v) ≥ θ₀`, `σ₁(-l) = σ₂(l)`, `σ₁(-l) ≤ -p(θ(u))`, and `σ₁(-l) = -p(θ(u))` whenever
`θ(u) > θ₀`, the boundary work satisfies
`σ₁(-l)(v₁(-l) - u₁(-l)) - σ₂(l)(v₂(l) - u₂(l)) ≥ -p(θ(u))(θ(u) - θ(v))`. -/
theorem contact_boundary_ineq {a b l θ₀ σ₁_end σ₂_end : ℝ} (ha : a < -l) (hb : l < b)
    (p : ℝ → ℝ) (u v : SpringRodsSpace a b l ha hb)
    (huθ : θ₀ ≤ springLength ha hb u)
    (hvθ : θ₀ ≤ springLength ha hb v)
    (hσ_eq : σ₁_end = σ₂_end)
    (hσ_le : σ₁_end ≤ -p (springLength ha hb u))
    (hσ_open : θ₀ < springLength ha hb u → σ₁_end = -p (springLength ha hb u)) :
    -p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) ≤
      σ₁_end * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1) -
        σ₂_end * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) := by
  have hdiff : rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1 -
      (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) =
      springLength ha hb u - springLength ha hb v := by
    simp only [springLength_def]
    ring
  have hwork : σ₁_end * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1) -
      σ₂_end * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) =
      (σ₁_end + p (springLength ha hb u)) * (springLength ha hb u - springLength ha hb v) -
        p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) := by
    rw [← hσ_eq, ← mul_sub, hdiff]
    ring
  rw [hwork]
  have hnonneg : 0 ≤ (σ₁_end + p (springLength ha hb u)) *
      (springLength ha hb u - springLength ha hb v) := by
    rcases huθ.eq_or_lt with heq | hlt
    · have hsum_nonpos : σ₁_end + p (springLength ha hb u) ≤ 0 := by linarith
      have hsub_nonpos : springLength ha hb u - springLength ha hb v ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos hsum_nonpos hsub_nonpos
    · rw [hσ_open hlt]
      simp
  linarith

/-- Specialization of `contact_boundary_ineq` to the unilateral nonpenetrability law `\eqref{2.4}`
at threshold `θ₀ = 0`. -/
theorem contact_boundary_ineq_of_isStrongContactSol {a b l : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} {p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hsol : IsStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂)
    {v : SpringRodsSpace a b l ha hb} (hv : v ∈ admissibleSet ha hb) :
    let u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
      (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1);
    -p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) ≤
      σ₁ (-l) * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1) -
        σ₂ l * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) := by
  intro u
  rcases hsol with ⟨_, _, _, _, ha0, hb0, hpen, hlt_case, heq_case⟩
  have hθu : springLength ha hb u = 2 * l + u₂ l - u₁ (-l) := by
    simp only [u, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
      RightPinnedH1.leftEndEval_ofContDiffOn]
    ring
  have huθ : 0 ≤ springLength ha hb u := by linarith
  have hσ_eq : σ₁ (-l) = σ₂ l := by
    rcases hpen.lt_or_eq with hlt | heq
    · exact (hlt_case hlt).1.trans (hlt_case hlt).2.symm
    · exact (heq_case heq).1
  have hσ_le : σ₁ (-l) ≤ -p (springLength ha hb u) := by
    rcases hpen.lt_or_eq with hlt | heq
    · rw [hθu, (hlt_case hlt).1]
    · have hθ0 : springLength ha hb u = 0 := by linarith
      rw [hθ0]
      exact (heq_case heq).2
  have hσ_open : 0 < springLength ha hb u → σ₁ (-l) = -p (springLength ha hb u) := by
    intro hpos
    have hlt : u₁ (-l) - u₂ l < 2 * l := by linarith
    rw [hθu]
    exact (hlt_case hlt).1
  exact contact_boundary_ineq ha hb p u v huθ hv hσ_eq hσ_le hσ_open

/-- **Variational derivation of Problem `𝒫_V` from Problem `𝒫`** (`\eqref{xx}`–`\eqref{vari}`).
Every `C¹` displacement-stress quadruple `(u₁, u₂, σ₁, σ₂)` satisfying the strong contact problem
`IsStrongContactSol` lifts via `ofContDiffOn` to a solution of the variational inequality
`IsSpringRodsVariationalSol`. -/
theorem isSpringRodsVariationalSol_of_isStrongContactSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l)))
    (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l)))
    (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hsol : IsStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂) :
    IsSpringRodsVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂
      (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
        (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)) := by
  set U₁ := LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1
  set U₂ := RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1
  set u := mkPair U₁ U₂
  have hpen := hsol.2.2.2.2.2.2.1
  have hu_adm : u ∈ admissibleSet ha hb := by
    rw [mem_admissibleSet_iff]
    have hθu : springLength ha hb u = 2 * l - u₁ (-l) + u₂ l := by
      simp [u, U₁, U₂]
    linarith
  refine ⟨hu_adm, fun v hv ↦ ?_⟩
  have hibp₁ := left_rod_ibp_eq ha hσ₁ hsol.2.2.1 U₁ (WithLp.ofLp v).1
  have hibp₂ := right_rod_ibp_eq hb hσ₂ hsol.2.2.2.1 U₂ (WithLp.ofLp v).2
  have hbnd : -p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) ≤
      σ₁ (-l) * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha U₁) -
        σ₂ l * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb U₂) :=
    contact_boundary_ineq_of_isStrongContactSol ha hb hu₁ hu₂ hsol hv
  have hconst₁ : (∫ x in Ioo a (-l),
      F₁ x (TauCeti.W1p.gradient U₁.toW1p x) *
        TauCeti.W1p.gradient ((WithLp.ofLp v).1 - U₁).toW1p x) =
      ∫ x in Ioo a (-l),
        σ₁ x * TauCeti.W1p.gradient ((WithLp.ofLp v).1 - U₁).toW1p x := by
    refine integral_congr_ae ?_
    filter_upwards [LeftPinnedH1.gradient_ofContDiffOn_ae ha hu₁ hsol.2.2.2.2.1,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ← hsol.1 x hmem]
  have hconst₂ : (∫ x in Ioo l b,
      F₂ x (TauCeti.W1p.gradient U₂.toW1p x) *
        TauCeti.W1p.gradient ((WithLp.ofLp v).2 - U₂).toW1p x) =
      ∫ x in Ioo l b,
        σ₂ x * TauCeti.W1p.gradient ((WithLp.ofLp v).2 - U₂).toW1p x := by
    refine integral_congr_ae ?_
    filter_upwards [RightPinnedH1.gradient_ofContDiffOn_ae hb hu₂ hsol.2.2.2.2.2.1,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ← hsol.2.1 x hmem]
  have hA := inner_elasticityOp_eq ha hb hF₁ hF₂ u (v - u)
  have hf := inner_bodyForceElem_eq ha hb hf₁ hf₂ (v - u)
  have hj := springFunctional_sub_self ha hb p u v
  have hvmu₁ : (WithLp.ofLp (v - u)).1 = (WithLp.ofLp v).1 - U₁ := rfl
  have hvmu₂ : (WithLp.ofLp (v - u)).2 = (WithLp.ofLp v).2 - U₂ := rfl
  have hu₁_eq : (WithLp.ofLp u).1 = U₁ := rfl
  have hu₂_eq : (WithLp.ofLp u).2 = U₂ := rfl
  rw [hu₁_eq, hu₂_eq, hvmu₁, hvmu₂, hconst₁, hconst₂, hibp₁, hibp₂] at hA
  rw [hvmu₁, hvmu₂] at hf
  linarith

end Papers.arxiv_2309_04365

end
