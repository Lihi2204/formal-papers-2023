module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E
   da Luz, "Asymmetric space-dependent systems: Partial stabilization through the addition of
   noise and exact solutions for a class of nonlinear Langevin equations",
   arXiv:2303.03188 (v1), https://arxiv.org/abs/2303.03188. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03188.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Nonlinear Dynamics & Implicit Solutions

Formalization of Section 2.1 (`sec:model-det`) and Appendix A (`appendix1`) of K. S. Fa,
C.-L. Ho, Y. B. Matos, and M. G. E. da Luz, *"Asymmetric space-dependent systems through
stochastic noise: Partial stabilization and exact solutions for a class of nonlinear Langevin
equations"*, `arXiv:2303.03188v1`, under standard Lean axioms.

## Main results

- `detDrift_sign_of_gt`, `detTrajectory_strictMono_of_gt`, `detTrajectory_strictAnti_of_gt`:
  Case (i) (`|a| / b > |μ| / 2`), showing the deterministic drift has the same sign as `a`
  and trajectories are strictly monotone on intervals.
- `detDrift_sign_of_lt`: Case (ii) (`|μ| / 2 > |a| / b`), showing the deterministic drift has
  the sign of `-μ * G x`.
- `detDrift_eq_zero_iff`: halting condition `|G x| ^ (μ - 1) * D x = 0` when
  `|a| / b ≠ |μ| / 2` (Eq. `eq:condition`).
- `powerLaw_nonvanishing_exponent`, `powerLaw_cases_a_b_c`: power-law asymptotic criterion
  `(2 - μ) * ν ≤ 1 - μ`, failure at `μ = 2`, and parameter subcases (a), (b-1), (b-2), (c)
  (Eqs. `eq-series`–`eq:mu-condition`).
- `fig2b_sinSq_cot`, `fig2c_sinSq_arctan`: trigonometric test models from Fig. 2(b) and
  Fig. 2(c).
- `implicitSolPos_ne_two_spec`, `implicitSolPos_two_spec`, `implicitSolNeg_ne_two_spec`,
  `implicitSolNeg_two_spec`: initial-value and ODE verification of the implicit analytic
  trajectories on `I^{(+)}` and `I^{(-)}` for `μ ≠ 2` and `μ = 2` (Appendix A.1–A.2).

## Source correspondence

Corresponds to `Langevin_KHML.tex`, Section 2.1 (`sec:model-det`)
and Appendix A (`appendix1`).
-/

namespace Papers.arxiv_2303_03188

public section

/-! ### Deterministic Drift Sign & Trajectory Monotonicity (Section 2.1) -/

private lemma abs_signReal_le_one (y : ℝ) : |signReal y| ≤ 1 := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · simp [hneg]
  · simp
  · simp [hpos]

private lemma abs_b_mul_sign_lt_abs_of_gt {a b μ : ℝ} (hb : 0 < b) (hgt : |μ| / 2 < |a| / b)
    (y : ℝ) : |b * μ * (signReal y / 2)| < |a| := by
  have h1 : b * (|μ| / 2) < |a| := by
    have := (lt_div_iff₀ hb).mp hgt
    linarith [mul_comm (|μ| / 2) b]
  have h2 : |b * μ * (signReal y / 2)| = b * |μ| * (|signReal y| / 2) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hb, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : b * |μ| * (|signReal y| / 2) ≤ b * (|μ| / 2) := by
    have hs : |signReal y| ≤ 1 := abs_signReal_le_one y
    have hnonneg : 0 ≤ b * |μ| := mul_nonneg hb.le (abs_nonneg μ)
    nlinarith
  linarith

/-- In Case (i) (`|a| / b > |μ| / 2`) with `a > 0` and `|G x| ^ (μ - 1) * D x > 0`, the
deterministic drift is strictly positive (Section 2.1, Case (i)). -/
theorem detDrift_pos_of_gt {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ}
    (hb : 0 < b) (hgt : |μ| / 2 < |a| / b) (ha : 0 < a)
    (hpos : 0 < |G x| ^ (μ - 1) * D x) :
    0 < detDrift a b μ D G x := by
  have hbound := abs_b_mul_sign_lt_abs_of_gt hb hgt (G x)
  rw [abs_of_pos ha] at hbound
  have hpre : 0 < a - b * μ * (signReal (G x) / 2) := by
    linarith [(abs_lt.mp hbound).2]
  rw [detDrift_apply, mul_assoc]
  exact mul_pos hpre hpos

/-- In Case (i) (`|a| / b > |μ| / 2`) with `a < 0` and `|G x| ^ (μ - 1) * D x > 0`, the
deterministic drift is strictly negative (Section 2.1, Case (i)). -/
theorem detDrift_neg_of_gt {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ}
    (hb : 0 < b) (hgt : |μ| / 2 < |a| / b) (ha : a < 0)
    (hpos : 0 < |G x| ^ (μ - 1) * D x) :
    detDrift a b μ D G x < 0 := by
  have hbound := abs_b_mul_sign_lt_abs_of_gt hb hgt (G x)
  rw [abs_of_neg ha] at hbound
  have hpre : a - b * μ * (signReal (G x) / 2) < 0 := by
    linarith [(abs_lt.mp hbound).1]
  rw [detDrift_apply, mul_assoc]
  exact mul_neg_of_neg_of_pos hpre hpos

/-- In Case (i) (`|a| / b > |μ| / 2`), whenever `|G x| ^ (μ - 1) * D x > 0`, the deterministic
drift has the same strict sign as `a` (Section 2.1, Case (i)). -/
theorem detDrift_sign_of_gt {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ}
    (hb : 0 < b) (hgt : |μ| / 2 < |a| / b) (hpos : 0 < |G x| ^ (μ - 1) * D x) :
    (0 < a → 0 < detDrift a b μ D G x) ∧ (a < 0 → detDrift a b μ D G x < 0) :=
  ⟨fun ha ↦ detDrift_pos_of_gt hb hgt ha hpos, fun ha ↦ detDrift_neg_of_gt hb hgt ha hpos⟩

/-- In Case (i) (`|a| / b > |μ| / 2`) with `a > 0`, any trajectory solving `dx/dt = detDrift`
on a convex time set `s` with `|G(x(t))|^(μ - 1) D(x(t)) > 0` is strictly increasing on `s`
(Section 2.1, Case (i)). -/
theorem detTrajectory_strictMono_of_gt {a b μ : ℝ} {D G x : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hb : 0 < b) (hgt : |μ| / 2 < |a| / b) (ha : 0 < a)
    (hx : ∀ t ∈ s, HasDerivAt x (detDrift a b μ D G (x t)) t)
    (hpos : ∀ t ∈ s, 0 < |G (x t)| ^ (μ - 1) * D (x t)) :
    StrictMonoOn x s := by
  have hcont : ContinuousOn x s :=
    fun t ht ↦ (hx t ht).differentiableAt.differentiableWithinAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hs hcont fun t ht ↦ ?_
  have hts : t ∈ s := interior_subset ht
  rw [(hx t hts).deriv]
  exact detDrift_pos_of_gt hb hgt ha (hpos t hts)

/-- In Case (i) (`|a| / b > |μ| / 2`) with `a < 0`, any trajectory solving `dx/dt = detDrift`
on a convex time set `s` with `|G(x(t))|^(μ - 1) D(x(t)) > 0` is strictly decreasing on `s`
(Section 2.1, Case (i)). -/
theorem detTrajectory_strictAnti_of_gt {a b μ : ℝ} {D G x : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hb : 0 < b) (hgt : |μ| / 2 < |a| / b) (ha : a < 0)
    (hx : ∀ t ∈ s, HasDerivAt x (detDrift a b μ D G (x t)) t)
    (hpos : ∀ t ∈ s, 0 < |G (x t)| ^ (μ - 1) * D (x t)) :
    StrictAntiOn x s := by
  have hcont : ContinuousOn x s :=
    fun t ht ↦ (hx t ht).differentiableAt.differentiableWithinAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg hs hcont fun t ht ↦ ?_
  have hts : t ∈ s := interior_subset ht
  rw [(hx t hts).deriv]
  exact detDrift_neg_of_gt hb hgt ha (hpos t hts)

/-- In Case (ii) (`|μ| / 2 > |a| / b`), for `G x ≠ 0` and `|G x| ^ (μ - 1) * D x > 0`, the
deterministic drift has the same strict sign as `-μ * G x` (Section 2.1, Case (ii)). -/
theorem detDrift_sign_of_lt {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ}
    (hb : 0 < b) (hlt : |a| / b < |μ| / 2) (hG : G x ≠ 0)
    (hpos : 0 < |G x| ^ (μ - 1) * D x) :
    (0 < detDrift a b μ D G x ↔ μ * G x < 0) ∧
      (detDrift a b μ D G x < 0 ↔ 0 < μ * G x) := by
  have hab : |a| < b * (|μ| / 2) := by
    have := (div_lt_iff₀ hb).mp hlt
    linarith [mul_comm (|μ| / 2) b]
  have hμ_ne : μ ≠ 0 := by
    intro h0
    simp [h0] at hab
    linarith [abs_nonneg a]
  have hpos_of_pre : 0 < a - b * μ * (signReal (G x) / 2) →
      0 < detDrift a b μ D G x ∧ ¬ detDrift a b μ D G x < 0 := by
    intro hpre
    have hd : 0 < detDrift a b μ D G x := by
      rw [detDrift_apply, mul_assoc]; exact mul_pos hpre hpos
    exact ⟨hd, hd.not_gt⟩
  have hneg_of_pre : a - b * μ * (signReal (G x) / 2) < 0 →
      ¬ 0 < detDrift a b μ D G x ∧ detDrift a b μ D G x < 0 := by
    intro hpre
    have hd : detDrift a b μ D G x < 0 := by
      rw [detDrift_apply, mul_assoc]; exact mul_neg_of_neg_of_pos hpre hpos
    exact ⟨hd.not_gt, hd⟩
  rcases lt_or_gt_of_ne hG with hGn | hGp <;> rcases lt_or_gt_of_ne hμ_ne with hμn | hμp
  · have hμG : 0 < μ * G x := mul_pos_of_neg_of_neg hμn hGn
    rw [abs_of_neg hμn] at hab
    have hpre : a - b * μ * (signReal (G x) / 2) < 0 := by
      rw [signReal_of_neg hGn]; linarith [(abs_lt.mp hab).2]
    obtain ⟨h1, h2⟩ := hneg_of_pre hpre
    exact ⟨iff_of_false h1 hμG.not_gt, iff_of_true h2 hμG⟩
  · have hμG : μ * G x < 0 := mul_neg_of_pos_of_neg hμp hGn
    rw [abs_of_pos hμp] at hab
    have hpre : 0 < a - b * μ * (signReal (G x) / 2) := by
      rw [signReal_of_neg hGn]; linarith [(abs_lt.mp hab).1]
    obtain ⟨h1, h2⟩ := hpos_of_pre hpre
    exact ⟨iff_of_true h1 hμG, iff_of_false h2 hμG.not_gt⟩
  · have hμG : μ * G x < 0 := mul_neg_of_neg_of_pos hμn hGp
    rw [abs_of_neg hμn] at hab
    have hpre : 0 < a - b * μ * (signReal (G x) / 2) := by
      rw [signReal_of_pos hGp]; linarith [(abs_lt.mp hab).1]
    obtain ⟨h1, h2⟩ := hpos_of_pre hpre
    exact ⟨iff_of_true h1 hμG, iff_of_false h2 hμG.not_gt⟩
  · have hμG : 0 < μ * G x := mul_pos hμp hGp
    rw [abs_of_pos hμp] at hab
    have hpre : a - b * μ * (signReal (G x) / 2) < 0 := by
      rw [signReal_of_pos hGp]; linarith [(abs_lt.mp hab).2]
    obtain ⟨h1, h2⟩ := hneg_of_pre hpre
    exact ⟨iff_of_false h1 hμG.not_gt, iff_of_true h2 hμG⟩

/-- Halting criterion: for `b > 0`, `|a| / b ≠ |μ| / 2`, and `a ≠ 0 ∨ G x ≠ 0` (excluding the
degenerate `a = 0, G x = 0` point where `signReal 0 = 0`), the deterministic drift vanishes if and
only if `|G x| ^ (μ - 1) * D x = 0` (Eq. `eq:condition`). -/
theorem detDrift_eq_zero_iff {a b μ : ℝ} {D G : ℝ → ℝ} {x : ℝ}
    (hb : 0 < b) (hne : |a| / b ≠ |μ| / 2) (haG : a ≠ 0 ∨ G x ≠ 0) :
    detDrift a b μ D G x = 0 ↔ |G x| ^ (μ - 1) * D x = 0 := by
  rw [detDrift_apply, mul_assoc, mul_eq_zero]
  refine or_iff_right_of_imp fun hpre ↦ absurd ?_ hne
  have ha_eq : a = b * μ * (signReal (G x) / 2) := sub_eq_zero.mp hpre
  rcases eq_or_ne (G x) 0 with hG0 | hGne
  · rw [hG0, signReal_zero, zero_div, mul_zero] at ha_eq
    exact absurd ha_eq (haG.resolve_right (not_not.mpr hG0))
  · have hsq : (signReal (G x)) ^ 2 = 1 := signReal_sq_of_ne_zero hGne
    have habs_s : |signReal (G x)| = 1 := by
      have : |signReal (G x)| ^ 2 = 1 := by rw [sq_abs, hsq]
      nlinarith [abs_nonneg (signReal (G x))]
    rw [ha_eq, abs_mul, abs_mul, abs_div, abs_of_pos hb,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), habs_s]
    field_simp [hb.ne']

/-! ### Power-Law Asymptotic Criterion & Regimes (Section 2.1) -/

/-- Near `xBar`, the leading power-law terms `D(x) = d * (x - xBar) ^ ν` and
`G(x) = g * (x - xBar) ^ γ` satisfy `dG/dx = 1 / D(x)` on `(xBar, ∞)` when `g * d * γ = 1`
and `γ + ν = 1` (Eqs. `eq1a-det` and `eq-series`). -/
theorem powerLaw_primitive_hasDerivAt {d g ν γ xBar x : ℝ}
    (hd : d ≠ 0) (hgdγ : g * d * γ = 1) (hγν : γ + ν = 1) (hx : xBar < x) :
    HasDerivAt (fun y ↦ g * (y - xBar) ^ γ) (1 / (d * (x - xBar) ^ ν)) x := by
  have hx0 : 0 < x - xBar := sub_pos.mpr hx
  have hsub : HasDerivAt (fun y ↦ y - xBar) 1 x := (hasDerivAt_id x).sub_const xBar
  have hrpow : HasDerivAt (fun y ↦ (y - xBar) ^ γ) (γ * (x - xBar) ^ (γ - 1) * 1) x :=
    HasDerivAt.comp x (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hx0.ne')) hsub
  have hmul := hrpow.const_mul g
  convert hmul using 1
  have hexp : γ - 1 = -ν := by linarith
  rw [hexp, Real.rpow_neg hx0.le]
  have hrpow_ne : (x - xBar) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx0 ν).ne'
  field_simp [hd, hrpow_ne]
  linarith

/-- Non-vanishing exponent criterion for power-law leading terms `D(x) ~ d (x - xBar)^ν` and
`G(x) ~ g (x - xBar)^γ` with `γ + ν = 1`:
(a) `ν + (μ - 1) * γ ≤ 0 ↔ (2 - μ) * ν ≤ 1 - μ`, and
(b) the inequality fails at `μ = 2` since `ν + (2 - 1) * γ = 1 > 0`
(Eqs. `exp-condition` and `eq:mu-condition`). -/
theorem powerLaw_nonvanishing_exponent {ν γ μ : ℝ} (hγν : γ + ν = 1) :
    (ν + (μ - 1) * γ ≤ 0 ↔ (2 - μ) * ν ≤ 1 - μ) ∧
      (ν + (2 - 1) * γ = 1 ∧ (0 : ℝ) < 1) := by
  have hγ_eq : γ = 1 - ν := by linarith
  refine ⟨?_, ⟨by linarith, zero_lt_one⟩⟩
  have hid : ν + (μ - 1) * γ = (2 - μ) * ν - (1 - μ) := by
    rw [hγ_eq]; ring
  rw [hid, sub_nonpos]

/-- Parameter subcases (a), (b-1), (b-2), and (c) derived from `(2 - μ) * ν ≤ 1 - μ`
(Section 2.1, items (a)–(c)). -/
theorem powerLaw_cases_a_b_c {ν γ : ℝ} :
    ((2 - (1 : ℝ)) * ν ≤ 1 - 1 ↔ ν ≤ 0) ∧
      (∀ μ : ℝ, 0 < ν → μ < 1 →
        ((2 - μ) * ν ≤ 1 - μ ↔ ν ≤ (1 - μ) / (2 - μ)) ∧ (1 - μ) / (2 - μ) < 1) ∧
      (∀ μ : ℝ, 0 < ν → 2 < μ →
        ((2 - μ) * ν ≤ 1 - μ ↔ (μ - 1) / (μ - 2) ≤ ν) ∧ 1 < (μ - 1) / (μ - 2)) ∧
      (∀ μ : ℝ, 0 < γ → ν < 0 → 1 < μ → (2 - μ) * ν ≤ 1 - μ → 1 < μ ∧ μ < 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro μ _hν hμ
    have h2μ : 0 < 2 - μ := by linarith
    refine ⟨?_, ?_⟩
    · rw [mul_comm, le_div_iff₀ h2μ]
    · rw [div_lt_one h2μ]; linarith
  · intro μ _hν hμ
    have hμ2 : 0 < μ - 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hμ2]
      constructor <;> intro h <;> nlinarith
    · rw [one_lt_div hμ2]; linarith
  · intro μ _hγ hν hμ hcond
    refine ⟨hμ, ?_⟩
    by_contra hge
    push Not at hge
    have h2μ : 2 - μ ≤ 0 := by linarith
    have hprod : 0 ≤ (2 - μ) * ν := mul_nonneg_of_nonpos_of_nonpos h2μ hν.le
    linarith

/-! ### Illustrative Trigonometric Examples (Section 2.1, Fig. 2) -/

/-- Fig. 2(b) example: for `D(x) = sin^2(x)`, `G(x) = -cos(x) / sin(x)` (`-cot(x)`), and
`μ = 3`, we have `dG/dx = 1 / D(x)` wherever `sin(x) ≠ 0`, and `|G(x)|^(3 - 1) D(x) = cos^2(x)`,
which equals `1 - sin^2(x)` (hence `1` at zeros of `D`) and vanishes at zeros of `G`. -/
theorem fig2b_sinSq_cot (x : ℝ) :
    (Real.sin x ≠ 0 →
      HasDerivAt (fun y ↦ -Real.cos y / Real.sin y) (1 / (Real.sin x) ^ 2) x ∧
        |-Real.cos x / Real.sin x| ^ ((3 : ℝ) - 1) * (Real.sin x) ^ 2 = (Real.cos x) ^ 2) ∧
      (Real.cos x) ^ 2 = 1 - (Real.sin x) ^ 2 ∧
      (Real.cos x = 0 →
        |-Real.cos x / Real.sin x| ^ ((3 : ℝ) - 1) * (Real.sin x) ^ 2 = 0) := by
  refine ⟨fun hsin ↦ ⟨?_, ?_⟩, ?_, fun hcos ↦ ?_⟩
  · have hnum : HasDerivAt (fun y ↦ -Real.cos y) (-(-Real.sin x)) x :=
      (Real.hasDerivAt_cos x).neg
    have hdiv := hnum.div (Real.hasDerivAt_sin x) hsin
    convert hdiv using 1
    have hpyth := Real.sin_sq_add_cos_sq x
    field_simp [hsin]
    linarith
  · have hexp : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast, sq_abs]
    field_simp [hsin]
  · linarith [Real.sin_sq_add_cos_sq x]
  · have hexp : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
    simp [hcos, hexp]

/-- Fig. 2(c) example: for `D(x) = 1/2 + sin^2(x)`,
`G(x) = (2 / √3) arctan(√3 tan(x))`, and `μ = 11 / 10`, on `(-π / 2, π / 2)` we have
`dG/dx = 1 / D(x)`, and for `x ≠ 0` the product `|G(x)|^(11/10 - 1) D(x)` is strictly
positive. -/
theorem fig2c_sinSq_arctan {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun y ↦ 2 / Real.sqrt 3 * Real.arctan (Real.sqrt 3 * Real.tan y))
      (1 / (1 / 2 + (Real.sin x) ^ 2)) x ∧
      (x ≠ 0 →
        0 < |2 / Real.sqrt 3 * Real.arctan (Real.sqrt 3 * Real.tan x)| ^ ((11 : ℝ) / 10 - 1) *
          (1 / 2 + (Real.sin x) ^ 2)) := by
  have hx' : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using hx
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx'
  have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  refine ⟨?_, fun hx0 ↦ ?_⟩
  · have htan : HasDerivAt Real.tan (1 / (Real.cos x) ^ 2) x := Real.hasDerivAt_tan hcos_ne
    have hmul : HasDerivAt (fun y ↦ Real.sqrt 3 * Real.tan y)
        (Real.sqrt 3 * (1 / (Real.cos x) ^ 2)) x := htan.const_mul (Real.sqrt 3)
    have harctan := HasDerivAt.comp x (Real.hasDerivAt_arctan (Real.sqrt 3 * Real.tan x)) hmul
    have hfull : HasDerivAt (fun y ↦ 2 / Real.sqrt 3 * Real.arctan (Real.sqrt 3 * Real.tan y))
        (2 / Real.sqrt 3 * (1 / (1 + (Real.sqrt 3 * Real.tan x) ^ 2) *
          (Real.sqrt 3 * (1 / (Real.cos x) ^ 2)))) x :=
      harctan.const_mul (2 / Real.sqrt 3)
    convert hfull using 1
    rw [Real.tan_eq_sin_div_cos]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpyth := Real.sin_sq_add_cos_sq x
    have hD_pos : 0 < 1 / 2 + (Real.sin x) ^ 2 := by positivity
    field_simp [hcos_ne, hsq3_ne, hD_pos.ne']
    nlinarith [sq_nonneg (Real.sin x), sq_nonneg (Real.cos x)]
  · have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    have htan_ne : Real.tan x ≠ 0 := by
      intro htan0
      have hinj := Real.strictMonoOn_tan.injOn hx' h0_mem (htan0.trans Real.tan_zero.symm)
      exact hx0 hinj
    have harg_ne : Real.sqrt 3 * Real.tan x ≠ 0 := mul_ne_zero hsq3_ne htan_ne
    have harctan_ne : Real.arctan (Real.sqrt 3 * Real.tan x) ≠ 0 := by
      intro ha0
      exact harg_ne (Real.arctan_strictMono.injective (ha0.trans Real.arctan_zero.symm))
    have hG_ne : 2 / Real.sqrt 3 * Real.arctan (Real.sqrt 3 * Real.tan x) ≠ 0 :=
      mul_ne_zero (div_ne_zero two_ne_zero hsq3_ne) harctan_ne
    have hG_abs : 0 < |2 / Real.sqrt 3 * Real.arctan (Real.sqrt 3 * Real.tan x)| :=
      abs_pos.mpr hG_ne
    have hD_pos : 0 < 1 / 2 + (Real.sin x) ^ 2 := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hG_abs _) hD_pos

/-! ### Implicit Analytic Trajectories on `I^{(+)}` and `I^{(-)}` (Appendix A) -/

private lemma hasDerivAt_leftInverse_of_open {U : Set ℝ} {D G GInv : ℝ → ℝ} {y : ℝ}
    (hU : IsOpen U) (hy : y ∈ U)
    (hInv : ∀ z ∈ U, GInv (G z) = z)
    (hG : ∀ z ∈ U, HasDerivAt G (1 / D z) z)
    (hD : D y ≠ 0) :
    HasDerivAt GInv (D y) (G y) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  have hIU : Set.Ioo (y - δ) (y + δ) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hyI : y ∈ Set.Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
  have hGc : ContinuousOn G (Set.Ioo (y - δ) (y + δ)) :=
    fun z hz ↦ (hG z (hIU hz)).differentiableAt.differentiableWithinAt.continuousWithinAt
  have hGinj : Set.InjOn G (Set.Ioo (y - δ) (y + δ)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    calc
      z₁ = GInv (G z₁) := (hInv z₁ (hIU hz₁)).symm
      _ = GInv (G z₂) := by rw [hEq]
      _ = z₂ := hInv z₂ (hIU hz₂)
  have hmono_or_anti :
      StrictMonoOn G (Set.Ioo (y - δ) (y + δ)) ∨ StrictAntiOn G (Set.Ioo (y - δ) (y + δ)) :=
    ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith : y - δ < y + δ) hGc hGinj
  have hnhds_sub : ∀ r : ℝ, 0 < r → r < δ →
      ∃ V ∈ nhds (G y), ∀ u ∈ V, ∃ z ∈ Set.Ioo (y - r) (y + r), G z = u := by
    intro r hr0 hrδ
    have hsub : Set.Icc (y - r) (y + r) ⊆ Set.Ioo (y - δ) (y + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have haI : y - r ∈ Set.Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
    have hbI : y + r ∈ Set.Ioo (y - δ) (y + δ) := ⟨by linarith, by linarith⟩
    rcases hmono_or_anti with hmono | hanti
    · refine ⟨Set.Ioo (G (y - r)) (G (y + r)),
        Ioo_mem_nhds (hmono haI hyI (by linarith)) (hmono hyI hbI (by linarith)), fun u hu ↦ ?_⟩
      exact intermediate_value_Ioo (by linarith) (hGc.mono hsub) hu
    · refine ⟨Set.Ioo (G (y + r)) (G (y - r)),
        Ioo_mem_nhds (hanti hyI hbI (by linarith)) (hanti haI hyI (by linarith)), fun u hu ↦ ?_⟩
      exact intermediate_value_Ioo' (by linarith) (hGc.mono hsub) hu
  obtain ⟨V₀, hV₀, hV₀_sub⟩ := hnhds_sub (δ / 2) (half_pos hδ) (half_lt_self hδ)
  have hfg : ∀ᶠ u in nhds (G y), G (GInv u) = u := by
    filter_upwards [hV₀] with u hu
    obtain ⟨z, hz, rfl⟩ := hV₀_sub u hu
    exact congrArg G (hInv z (hIU ⟨by linarith [hz.1], by linarith [hz.2]⟩))
  have hGInvCont : ContinuousAt GInv (G y) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r : ℝ := min (δ / 2) (ε / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ) (half_pos hε)
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    obtain ⟨V, hV, hV_sub⟩ := hnhds_sub r hr0 hrδ
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨η, hη, fun {u} hu ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := hV_sub u (hη_sub hu)
    have hzU : z ∈ U := hIU ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hInv z hzU, hInv y hy, Real.dist_eq, abs_lt]
    have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hG' : HasDerivAt G (1 / D y) (GInv (G y)) := by
    rw [hInv y hy]; exact hG y hy
  have hne : (1 / D y) ≠ 0 := one_div_ne_zero hD
  have hres := HasDerivAt.of_local_left_inverse hGInvCont hG' hne hfg
  simpa only [one_div, inv_inv] using hres

/-- Appendix A.1 (`μ ≠ 2`, `x(t) ∈ I^{(+)}`): the implicit trajectory `implicitSolPos` satisfies
the initial condition `x(t0) = x0` and solves `dx/dt = detDrift a b μ D G (x(t))`. -/
theorem implicitSolPos_ne_two_spec {a b μ G0 t0 t : ℝ} {U : Set ℝ} {D G GInv : ℝ → ℝ} {x0 : ℝ}
    (hμ : μ ≠ 2) (hU : IsOpen U) (hx0 : x0 ∈ U) (hG0_eq : G x0 = G0) (hG0 : 0 < G0)
    (hspec : ∀ y ∈ U, 0 < G y ∧ GInv (G y) = y ∧ HasDerivAt G (1 / D y) y ∧ D y ≠ 0)
    (hu : 0 < (a - b * μ / 2) * (2 - μ) * (t - t0) + G0 ^ (2 - μ))
    (hw : ((a - b * μ / 2) * (2 - μ) * (t - t0) + G0 ^ (2 - μ)) ^ ((1 : ℝ) / (2 - μ)) ∈
      G '' U) :
    implicitSolPos a b μ G0 t0 GInv t0 = x0 ∧
      HasDerivAt (implicitSolPos a b μ G0 t0 GInv)
        (detDrift a b μ D G (implicitSolPos a b μ G0 t0 GInv t)) t := by
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  refine ⟨?_, ?_⟩
  · rw [implicitSolPos_of_ne_two a b μ G0 t0 GInv t0 hμ]
    simp only [sub_self, mul_zero, zero_add, one_div]
    rw [Real.rpow_rpow_inv hG0.le h2μ, ← hG0_eq, (hspec x0 hx0).2.1]
  · let c : ℝ := a - b * μ / 2
    let u : ℝ → ℝ := fun s ↦ c * (2 - μ) * (s - t0) + G0 ^ (2 - μ)
    let w : ℝ → ℝ := fun s ↦ (u s) ^ ((1 : ℝ) / (2 - μ))
    have hfun : implicitSolPos a b μ G0 t0 GInv = fun s ↦ GInv (w s) := by
      ext s; exact implicitSolPos_of_ne_two a b μ G0 t0 GInv s hμ
    rw [hfun]
    rcases hw with ⟨y, hyU, hGy⟩
    have hwt : w t = G y := hGy.symm
    have hx_eq : GInv (w t) = y := by rw [hwt, (hspec y hyU).2.1]
    have hGy_pos : 0 < G y := (hspec y hyU).1
    have hGInv_deriv : HasDerivAt GInv (D y) (w t) := by
      rw [hwt]
      exact hasDerivAt_leftInverse_of_open hU hyU (fun z hz ↦ (hspec z hz).2.1)
        (fun z hz ↦ (hspec z hz).2.2.1) (hspec y hyU).2.2.2
    have hu_deriv : HasDerivAt u (c * (2 - μ)) t := by
      have hsub : HasDerivAt (fun s ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      simpa [u] using (hsub.const_mul (c * (2 - μ))).add_const (G0 ^ (2 - μ))
    have hw_deriv : HasDerivAt w (c * (G y) ^ (μ - 1)) t := by
      have hr : HasDerivAt w ((1 : ℝ) / (2 - μ) * (u t) ^ ((1 : ℝ) / (2 - μ) - 1) *
          (c * (2 - μ))) t :=
        HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / (2 - μ)) (Or.inl hu.ne'))
          hu_deriv
      convert hr using 1
      have hpow : (u t) ^ ((1 : ℝ) / (2 - μ) - 1) = (G y) ^ (μ - 1) := by
        rw [← hwt]; dsimp [w]
        rw [← Real.rpow_mul hu.le]
        congr 1; field_simp [h2μ]; ring
      rw [hpow]; field_simp [h2μ]
    have hcomp : HasDerivAt (fun s ↦ GInv (w s)) (D y * (c * (G y) ^ (μ - 1))) t :=
      hGInv_deriv.comp t hw_deriv
    convert hcomp using 1
    dsimp only
    rw [hx_eq, detDrift_apply, signReal_of_pos hGy_pos, abs_of_pos hGy_pos]
    dsimp [c]; ring

/-- Appendix A.1 (`μ = 2`, `x(t) ∈ I^{(+)}`): the implicit trajectory `implicitSolPos` satisfies
the initial condition `x(t0) = x0` and solves `dx/dt = detDrift a b 2 D G (x(t))`. -/
theorem implicitSolPos_two_spec {a b G0 t0 t : ℝ} {U : Set ℝ} {D G GInv : ℝ → ℝ} {x0 : ℝ}
    (hU : IsOpen U) (hx0 : x0 ∈ U) (hG0_eq : G x0 = G0)
    (hspec : ∀ y ∈ U, 0 < G y ∧ GInv (G y) = y ∧ HasDerivAt G (1 / D y) y ∧ D y ≠ 0)
    (hw : G0 * Real.exp ((a - b) * (t - t0)) ∈ G '' U) :
    implicitSolPos a b 2 G0 t0 GInv t0 = x0 ∧
      HasDerivAt (implicitSolPos a b 2 G0 t0 GInv)
        (detDrift a b 2 D G (implicitSolPos a b 2 G0 t0 GInv t)) t := by
  refine ⟨?_, ?_⟩
  · rw [implicitSolPos_of_eq_two]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [← hG0_eq, (hspec x0 hx0).2.1]
  · let w : ℝ → ℝ := fun s ↦ G0 * Real.exp ((a - b) * (s - t0))
    have hfun : implicitSolPos a b 2 G0 t0 GInv = fun s ↦ GInv (w s) := by
      ext s; exact implicitSolPos_of_eq_two a b G0 t0 GInv s
    rw [hfun]
    rcases hw with ⟨y, hyU, hGy⟩
    have hwt : w t = G y := hGy.symm
    have hx_eq : GInv (w t) = y := by rw [hwt, (hspec y hyU).2.1]
    have hGy_pos : 0 < G y := (hspec y hyU).1
    have hGInv_deriv : HasDerivAt GInv (D y) (w t) := by
      rw [hwt]
      exact hasDerivAt_leftInverse_of_open hU hyU (fun z hz ↦ (hspec z hz).2.1)
        (fun z hz ↦ (hspec z hz).2.2.1) (hspec y hyU).2.2.2
    have hw_deriv : HasDerivAt w ((a - b) * G y) t := by
      have hsub : HasDerivAt (fun s ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      have hexp := ((hsub.const_mul (a - b)).exp).const_mul G0
      convert hexp using 1
      rw [← hwt]; dsimp [w]; ring
    have hcomp : HasDerivAt (fun s ↦ GInv (w s)) (D y * ((a - b) * G y)) t :=
      hGInv_deriv.comp t hw_deriv
    convert hcomp using 1
    dsimp only
    rw [hx_eq, detDrift_apply, signReal_of_pos hGy_pos, abs_of_pos hGy_pos]
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp1, Real.rpow_one]; ring

/-- Appendix A.2 (`μ ≠ 2`, `x(t) ∈ I^{(-)}`): the implicit trajectory `implicitSolNeg` satisfies
the initial condition `x(t0) = x0` and solves `dx/dt = detDrift a b μ D G (x(t))`. -/
theorem implicitSolNeg_ne_two_spec {a b μ G0 t0 t : ℝ} {U : Set ℝ} {D G GInv : ℝ → ℝ} {x0 : ℝ}
    (hμ : μ ≠ 2) (hU : IsOpen U) (hx0 : x0 ∈ U) (hG0_eq : G x0 = G0) (hG0 : G0 < 0)
    (hspec : ∀ y ∈ U, G y < 0 ∧ GInv (G y) = y ∧ HasDerivAt G (1 / D y) y ∧ D y ≠ 0)
    (hu : 0 < (a + b * μ / 2) * (μ - 2) * (t - t0) + (-G0) ^ (2 - μ))
    (hw : -(((a + b * μ / 2) * (μ - 2) * (t - t0) + (-G0) ^ (2 - μ)) ^
      ((1 : ℝ) / (2 - μ))) ∈ G '' U) :
    implicitSolNeg a b μ G0 t0 GInv t0 = x0 ∧
      HasDerivAt (implicitSolNeg a b μ G0 t0 GInv)
        (detDrift a b μ D G (implicitSolNeg a b μ G0 t0 GInv t)) t := by
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hnegG0 : 0 < -G0 := neg_pos.mpr hG0
  refine ⟨?_, ?_⟩
  · rw [implicitSolNeg_of_ne_two a b μ G0 t0 GInv t0 hμ]
    simp only [sub_self, mul_zero, zero_add, one_div]
    rw [Real.rpow_rpow_inv hnegG0.le h2μ, neg_neg, ← hG0_eq, (hspec x0 hx0).2.1]
  · let d : ℝ := a + b * μ / 2
    let u : ℝ → ℝ := fun s ↦ d * (μ - 2) * (s - t0) + (-G0) ^ (2 - μ)
    let r : ℝ → ℝ := fun s ↦ (u s) ^ ((1 : ℝ) / (2 - μ))
    let w : ℝ → ℝ := fun s ↦ -r s
    have hfun : implicitSolNeg a b μ G0 t0 GInv = fun s ↦ GInv (w s) := by
      ext s; exact implicitSolNeg_of_ne_two a b μ G0 t0 GInv s hμ
    rw [hfun]
    rcases hw with ⟨y, hyU, hGy⟩
    have hwt : w t = G y := hGy.symm
    have hx_eq : GInv (w t) = y := by rw [hwt, (hspec y hyU).2.1]
    have hGy_neg : G y < 0 := (hspec y hyU).1
    have hGInv_deriv : HasDerivAt GInv (D y) (w t) := by
      rw [hwt]
      exact hasDerivAt_leftInverse_of_open hU hyU (fun z hz ↦ (hspec z hz).2.1)
        (fun z hz ↦ (hspec z hz).2.2.1) (hspec y hyU).2.2.2
    have hu_deriv : HasDerivAt u (d * (μ - 2)) t := by
      have hsub : HasDerivAt (fun s ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      simpa [u] using (hsub.const_mul (d * (μ - 2))).add_const ((-G0) ^ (2 - μ))
    have hr_deriv : HasDerivAt r (-d * (-G y) ^ (μ - 1)) t := by
      have hr : HasDerivAt r ((1 : ℝ) / (2 - μ) * (u t) ^ ((1 : ℝ) / (2 - μ) - 1) *
          (d * (μ - 2))) t :=
        HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / (2 - μ)) (Or.inl hu.ne'))
          hu_deriv
      convert hr using 1
      have hpow : (u t) ^ ((1 : ℝ) / (2 - μ) - 1) = (-G y) ^ (μ - 1) := by
        have hrt : r t = -G y := by
          have hwt' : -r t = G y := hwt
          linarith
        rw [← hrt]; dsimp [r]
        rw [← Real.rpow_mul hu.le]
        congr 1; field_simp [h2μ]; ring
      rw [hpow]; field_simp [h2μ]; ring
    have hw_deriv : HasDerivAt w (d * (-G y) ^ (μ - 1)) t := by
      have hneg : HasDerivAt w (-(-d * (-G y) ^ (μ - 1))) t := hr_deriv.neg
      convert hneg using 1; ring
    have hcomp : HasDerivAt (fun s ↦ GInv (w s)) (D y * (d * (-G y) ^ (μ - 1))) t :=
      hGInv_deriv.comp t hw_deriv
    convert hcomp using 1
    dsimp only
    rw [hx_eq, detDrift_apply, signReal_of_neg hGy_neg, abs_of_neg hGy_neg]
    dsimp [d]; ring

/-- Appendix A.2 (`μ = 2`, `x(t) ∈ I^{(-)}`): the implicit trajectory `implicitSolNeg` satisfies
the initial condition `x(t0) = x0` and solves `dx/dt = detDrift a b 2 D G (x(t))`. -/
theorem implicitSolNeg_two_spec {a b G0 t0 t : ℝ} {U : Set ℝ} {D G GInv : ℝ → ℝ} {x0 : ℝ}
    (hU : IsOpen U) (hx0 : x0 ∈ U) (hG0_eq : G x0 = G0)
    (hspec : ∀ y ∈ U, G y < 0 ∧ GInv (G y) = y ∧ HasDerivAt G (1 / D y) y ∧ D y ≠ 0)
    (hw : G0 * Real.exp (-(a + b) * (t - t0)) ∈ G '' U) :
    implicitSolNeg a b 2 G0 t0 GInv t0 = x0 ∧
      HasDerivAt (implicitSolNeg a b 2 G0 t0 GInv)
        (detDrift a b 2 D G (implicitSolNeg a b 2 G0 t0 GInv t)) t := by
  refine ⟨?_, ?_⟩
  · rw [implicitSolNeg_of_eq_two]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [← hG0_eq, (hspec x0 hx0).2.1]
  · let w : ℝ → ℝ := fun s ↦ G0 * Real.exp (-(a + b) * (s - t0))
    have hfun : implicitSolNeg a b 2 G0 t0 GInv = fun s ↦ GInv (w s) := by
      ext s; exact implicitSolNeg_of_eq_two a b G0 t0 GInv s
    rw [hfun]
    rcases hw with ⟨y, hyU, hGy⟩
    have hwt : w t = G y := hGy.symm
    have hx_eq : GInv (w t) = y := by rw [hwt, (hspec y hyU).2.1]
    have hGy_neg : G y < 0 := (hspec y hyU).1
    have hGInv_deriv : HasDerivAt GInv (D y) (w t) := by
      rw [hwt]
      exact hasDerivAt_leftInverse_of_open hU hyU (fun z hz ↦ (hspec z hz).2.1)
        (fun z hz ↦ (hspec z hz).2.2.1) (hspec y hyU).2.2.2
    have hw_deriv : HasDerivAt w (-(a + b) * G y) t := by
      have hsub : HasDerivAt (fun s ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      have hexp := ((hsub.const_mul (-(a + b))).exp).const_mul G0
      convert hexp using 1
      rw [← hwt]; dsimp [w]; ring
    have hcomp : HasDerivAt (fun s ↦ GInv (w s)) (D y * (-(a + b) * G y)) t :=
      hGInv_deriv.comp t hw_deriv
    convert hcomp using 1
    dsimp only
    rw [hx_eq, detDrift_apply, signReal_of_neg hGy_neg, abs_of_neg hGy_neg]
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hexp1, Real.rpow_one]; ring

end

end Papers.arxiv_2303_03188
