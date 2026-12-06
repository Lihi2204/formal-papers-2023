module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Homogeneous Boundary ODEs, Variation-of-Parameters Resolvent, and Smooth-Fit Barriers

This module develops the deterministic second-order ODE theory of Section 2 of Max-Olivier Hongler
and Renaud Rivier, *An exact bandit model for the risk-volatility tradeoff*
(`arXiv:2311.13461v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2311.13461».dirichlet_nonpos_of_discountedGenerator_nonneg`,
  `Papers.«arxiv-2311.13461».phragmen_lindelof_Ici`,
  `Papers.«arxiv-2311.13461».exists_satisfiesHomogeneousBoundaryODE`: maximum principle,
  polynomial barriers, Phragmén–Lindelöf decay, and global existence/uniqueness for
  `SatisfiesHomogeneousBoundaryODE`.
* `Papers.«arxiv-2311.13461».resolventSolution_isBounded_and_solves`,
  `Papers.«arxiv-2311.13461».resolventSolution_unique_of_bounded`: Lemma 2.3 establishing $C^2$
  regularity, global boundedness, and $\mathcal{L}_\alpha[p_\alpha] = -h$, together with Brownian
  motion sign counterexamples.
* `Papers.«arxiv-2311.13461».gittinsWronskianFormula_resolventSolution_eq`,
  `Papers.«arxiv-2311.13461».bm_satisfiesHomogeneousBoundaryODE`,
  `Papers.«arxiv-2311.13461».gittinsAnalyticFormula_bm_eq`: Wronskian-integral equivalence and
  Example 2.4 Brownian motion homogeneous fundamental solutions and closed-form Gittins index.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal ENNReal Topology ContDiff

/-! ### 1. Maximum principle, barriers, Phragmén–Lindelöf decay, and homogeneous ODEs -/

/-- At an interior local maximum $x_0$ with $u(x_0) > 0$, $\mathcal{L}_\alpha[u](x_0) < 0$. -/
theorem discountedGenerator_lt_zero_of_isLocalMax {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    {x₀ : ℝ} (hα : 0 < α) (hu : ContDiff ℝ 2 u) (hmax : IsLocalMax u x₀) (hpos : 0 < u x₀) :
    discountedGenerator σ μ α u x₀ < 0 := by
  have := itoGenerator_nonpos_of_isLocalMax μ (fun _ ↦ σ) hu hmax
  rw [discountedGenerator_def]; dsimp only; nlinarith

private lemma interior_max_lt_contradiction {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    {a b t : ℝ} (hα : 0 < α) (hu : ContDiff ℝ 2 u)
    (hode : ∀ y, discountedGenerator σ μ α u y = 0) (hab : a ≤ b) (ht : t ∈ Icc a b)
    (hpos : 0 < u t) (ha : u a < u t) (hb : u b < u t) : False := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    hu.continuous.continuousOn
  have ha' := lt_of_le_of_ne hxm.1 fun he ↦ by subst he; exact ha.not_ge (hmax ht)
  have hb' := lt_of_le_of_ne hxm.2 fun he ↦ by subst he; exact hb.not_ge (hmax ht)
  linarith [discountedGenerator_lt_zero_of_isLocalMax (σ := σ) (μ := μ) hα hu
    ((hmax.of_subset Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds ha' hb'))
    (hpos.trans_le (hmax ht)), hode xm]

/-- At an interior local minimum $x_0$ with $u(x_0) < 0$, $0 < \mathcal{L}_\alpha[u](x_0)$. -/
theorem discountedGenerator_gt_zero_of_isLocalMin {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    {x₀ : ℝ} (hα : 0 < α) (hu : ContDiff ℝ 2 u) (hmin : IsLocalMin u x₀) (hneg : u x₀ < 0) :
    0 < discountedGenerator σ μ α u x₀ := by
  have h := discountedGenerator_lt_zero_of_isLocalMax (σ := σ) (μ := μ) (u := -u) hα hu.neg
    hmin.neg (neg_pos.mpr hneg); rw [discountedGenerator_neg] at h; linarith

/-- Dirichlet comparison principle on $[a, b]$ for $\mathcal{L}_\alpha$. -/
theorem dirichlet_nonpos_of_discountedGenerator_nonneg {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hα : 0 < α) (hu : ContDiff ℝ 2 u) (ha : u a ≤ 0) (hb : u b ≤ 0)
    (hgen : ∀ x ∈ Ioo a b, 0 ≤ discountedGenerator σ μ α u x) : ∀ x ∈ Icc a b, u x ≤ 0 := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hu.continuous.continuousOn
  refine fun x hx ↦ (hmax hx).trans ?_; by_contra! hpos
  have ha' := lt_of_le_of_ne hx₀.1 fun h ↦ by subst h; linarith
  have hb' := lt_of_le_of_ne hx₀.2 fun h ↦ by subst h; linarith
  linarith [discountedGenerator_lt_zero_of_isLocalMax (σ := σ) (μ := μ) hα hu
    ((hmax.of_subset Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds ha' hb')) hpos,
    hgen x₀ ⟨ha', hb'⟩]

private lemma abs_le_of_dirichlet_barrier {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u B : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hα : 0 < α) (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    (ha : |u a| ≤ B a) (hb : |u b| ≤ B b) (hode : ∀ y, discountedGenerator σ μ α u y = 0)
    (hB_gen : ∀ y, discountedGenerator σ μ α B y ≤ 0) {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ B x :=
  have hle : ∀ {v : ℝ → ℝ}, ContDiff ℝ 2 v → (∀ y, discountedGenerator σ μ α v y = 0) →
      v a ≤ B a → v b ≤ B b → v x ≤ B x := fun {v} hv hvo hva hvb ↦
    sub_nonpos.mp <| dirichlet_nonpos_of_discountedGenerator_nonneg hab hα (hv.sub hB)
      (sub_nonpos.mpr hva) (sub_nonpos.mpr hvb) (fun y _ ↦ by
        change 0 ≤ discountedGenerator σ μ α (v - B) y
        rw [discountedGenerator_sub hv hB y, hvo y]; linarith [hB_gen y]) x hx
  abs_le.mpr ⟨neg_le.mp <| hle hu.neg (fun y ↦ by
      change discountedGenerator σ μ α (-u) y = 0; rw [discountedGenerator_neg, hode y, neg_zero])
      (neg_le.mpr (abs_le.mp ha).1) (neg_le.mpr (abs_le.mp hb).1),
    hle hu hode (abs_le.mp ha).2 (abs_le.mp hb).2⟩

/-- Global Lipschitz continuity of $\mu$ under `SatisfiesKaratzasDriftCondition`. -/
theorem SatisfiesKaratzasDriftCondition.exists_lipschitzWith {μ : ℝ → ℝ} {α α₀ β : ℝ}
    (hd : Differentiable ℝ μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) :
    ∃ K : ℝ≥0, LipschitzWith K μ := by
  rcases satisfiesKaratzasDriftCondition_iff.mp hK with ⟨-, -, hbd⟩
  refine ⟨Real.toNNReal (max |α - β| |α - α₀|), lipschitzWith_of_nnNorm_deriv_le hd fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ ((abs_nonneg _).trans (le_max_left _ _)), _root_.abs_le]
  exact ⟨by linarith [neg_abs_le (α - β), le_max_left |α - β| |α - α₀|, (hbd x).2],
    by linarith [le_abs_self (α - α₀), le_max_right |α - β| |α - α₀|, (hbd x).1]⟩

/-- Global linear drift bound $|\mu(x)| \le C_0 + C_1 |x|$ under
`SatisfiesKaratzasDriftCondition`. -/
theorem SatisfiesKaratzasDriftCondition.linear_growth {μ : ℝ → ℝ} {α α₀ β : ℝ}
    (hd : Differentiable ℝ μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) :
    ∃ C₀ C₁ : ℝ, ∀ x, |μ x| ≤ C₀ + C₁ * |x| := by
  obtain ⟨K, hLip⟩ := hK.exists_lipschitzWith hd; refine ⟨|μ 0|, K, fun x ↦ ?_⟩
  have hd0 := hLip.dist_le_mul x 0; simp only [Real.dist_eq, sub_zero] at hd0
  linarith [abs_sub_abs_le_abs_sub (μ x) (μ 0)]

private lemma contDiff2_of_deriv2 {f d1 d2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (d1 x) x)
    (h2 : ∀ x, HasDerivAt d1 (d2 x) x) (hc : Continuous d2) : ContDiff ℝ 2 f := by
  have hd1 : deriv f = d1 := funext fun x ↦ (h1 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (h1 x).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd1 ▸ h2 x).differentiableAt, by simpa [hd1, funext fun x ↦ (h2 x).deriv] using hc⟩⟩

/-- Second-derivative identity for solutions of $\mathcal{L}_\alpha[u] = 0$. -/
theorem discountedGenerator_eq_zero_deriv2 {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ} (hσ : 0 < σ)
    (hode : ∀ x, discountedGenerator σ μ α u x = 0) (x : ℝ) :
    deriv (deriv u) x = (2 * α / σ ^ 2) * u x - (2 * μ x / σ ^ 2) * deriv u x := by
  have h0 := hode x; rw [discountedGenerator_apply] at h0
  field_simp [pow_ne_zero 2 hσ.ne'] at h0 ⊢; linarith

private lemma deriv_comp_neg_apply {u : ℝ → ℝ} (hu : Differentiable ℝ u) (x : ℝ) :
    deriv (fun y ↦ u (-y)) x = -deriv u (-x) :=
  (((hu (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)).congr_deriv (by simp)).deriv

private lemma discountedGenerator_comp_neg (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (x : ℝ) :
    discountedGenerator σ (fun y ↦ -μ (-y)) α (fun y ↦ u (-y)) x =
      discountedGenerator σ μ α u (-x) := by
  have hdf := hu.differentiable two_ne_zero
  have hd2 : deriv (deriv (fun z ↦ u (-z))) x = deriv (deriv u) (-x) := by
    rw [show deriv (fun z ↦ u (-z)) = fun y ↦ -deriv u (-y) from
      funext (deriv_comp_neg_apply hdf)]
    exact (((hu.differentiable_deriv_two (-x)).hasDerivAt.scomp x
      (hasDerivAt_neg x)).neg.congr_deriv (by ring)).deriv
  rw [discountedGenerator_apply, discountedGenerator_apply, deriv_comp_neg_apply hdf x, hd2]; ring

private lemma discountedGenerator_linComb {σ : ℝ} {μ : ℝ → ℝ} {α c₁ c₂ : ℝ} {φ η : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) (x : ℝ) :
    discountedGenerator σ μ α (fun z ↦ c₁ * φ z + c₂ * η z) x =
      c₁ * discountedGenerator σ μ α φ x + c₂ * discountedGenerator σ μ α η x := by
  simpa only [Pi.add_def, discountedGenerator_const_mul] using
    discountedGenerator_add (σ := σ) (μ := μ) (α := α)
      (contDiff_const.mul hφ : ContDiff ℝ 2 fun z ↦ c₁ * φ z)
      (contDiff_const.mul hη : ContDiff ℝ 2 fun z ↦ c₂ * η z) x

private lemma isBounded_range_of_abs_le {f : ℝ → ℝ} {B : ℝ} (h : ∀ x, |f x| ≤ B) :
    Bornology.IsBounded (range f) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨B, by rintro _ ⟨x, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using h x⟩

private lemma abs_le_of_bounded {f : ℝ → ℝ} (h : Bornology.IsBounded (range f)) :
    ∃ B : ℝ, ∀ x, |f x| ≤ B :=
  let ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h
  ⟨B, fun x ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hB ⟨x, rfl⟩⟩

private lemma exists_lt_add_of_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hd : 0 < deriv f x₀) :
    ∀ b > 0, ∃ t ∈ Ioo 0 b, f x₀ < f (x₀ + t) := fun _ hb ↦ by
  obtain ⟨t, ht_sl, ht_m⟩ := ((hf.hasDerivAt.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsGT hb)).exists
  rw [smul_eq_mul] at ht_sl
  exact ⟨t, ht_m, by linarith [pos_of_mul_pos_right ht_sl (inv_nonneg.mpr ht_m.1.le)]⟩

/-- Polynomial superharmonic barriers $(1 + x^2)^{-\gamma}$ and $(1 + x^2)^\delta$ under a linear
drift bound on $\mu$. -/
theorem exists_polynomial_barriers_discountedGenerator {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2) ^ (-γ)) ∧ ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2) ^ δ) ∧
      (∀ x, discountedGenerator σ μ α (fun y ↦ (1 + y ^ 2) ^ (-γ)) x ≤
          -(α / 2) * (1 + x ^ 2) ^ (-γ) ∧ -(α / 2) * (1 + x ^ 2) ^ (-γ) < 0) ∧
      (∀ x, discountedGenerator σ μ α (fun y ↦ (1 + y ^ 2) ^ δ) x ≤
          -(α / 2) * (1 + x ^ 2) ^ δ ∧ -(α / 2) * (1 + x ^ 2) ^ δ < 0) := by
  rcases hlin with ⟨C₀, C₁, hμ⟩; let c₀ := max C₀ 0; let c₁ := max C₁ 0
  let D := 5 * σ ^ 2 + c₀ + 2 * c₁ + 1; have hD_pos : 0 < D := by positivity
  let p₀ := min 1 ((α / 2) / D); have hp₀_pos : 0 < p₀ := lt_min zero_lt_one (by positivity)
  have hq : ∀ p, |p| = p₀ → ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2) ^ p) ∧
      ∀ x, discountedGenerator σ μ α (fun y ↦ (1 + y ^ 2) ^ p) x ≤
        -(α / 2) * (1 + x ^ 2) ^ p ∧ -(α / 2) * (1 + x ^ 2) ^ p < 0 := fun p hpabs ↦ by
    have hq0 : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x ↦ by positivity
    have h1 : ∀ x, HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ p)
        (2 * p * x * (1 + x ^ 2) ^ (p - 1)) x := fun x ↦
      (((hasDerivAt_pow 2 x).const_add 1).rpow_const (p := p) (Or.inl (hq0 x).ne')).congr_deriv
        (by ring)
    have h2 : ∀ x, HasDerivAt (fun y : ℝ ↦ 2 * p * y * (1 + y ^ 2) ^ (p - 1))
        (2 * p * (1 + x ^ 2) ^ (p - 1) + 4 * p * (p - 1) * x ^ 2 * (1 + x ^ 2) ^ (p - 2)) x :=
      fun x ↦ by
        have hr := ((hasDerivAt_pow 2 x).const_add 1).rpow_const (p := p - 1) (Or.inl (hq0 x).ne')
        rw [show p - 1 - 1 = p - 2 by ring] at hr
        exact (((hasDerivAt_id x).const_mul (2 * p)).mul hr).congr_deriv (by norm_num; ring)
    have hc : Continuous (fun x : ℝ ↦ 1 + x ^ 2) := continuous_const.add (continuous_pow 2)
    refine ⟨contDiff2_of_deriv2 h1 h2 <|
      (continuous_const.mul (hc.rpow_const fun x ↦ Or.inl (hq0 x).ne')).add
        ((continuous_const.mul (continuous_pow 2)).mul
          (hc.rpow_const fun x ↦ Or.inl (hq0 x).ne')), fun x ↦ ?_⟩
    have hqp := hq0 x; have hfp := Real.rpow_pos_of_pos hqp p
    have hd2 : deriv (deriv (fun y : ℝ ↦ (1 + y ^ 2) ^ p)) x = 2 * p * (1 + x ^ 2) ^ (p - 1) +
        4 * p * (p - 1) * x ^ 2 * (1 + x ^ 2) ^ (p - 2) := by
      rw [show deriv (fun y ↦ (1 + y ^ 2) ^ p) = fun y ↦ 2 * p * y * (1 + y ^ 2) ^ (p - 1) from
        funext fun y ↦ (h1 y).deriv]; exact (h2 x).deriv
    rw [discountedGenerator_apply, (h1 x).deriv, hd2, Real.rpow_sub hqp, Real.rpow_one,
      Real.rpow_sub hqp, Real.rpow_two]
    have hpb := abs_le.mp (hpabs.trans_le (min_le_left _ _))
    have ha1 : p / (1 + x ^ 2) ≤ p₀ := (div_le_iff₀ hqp).mpr
      (by rw [← hpabs]; nlinarith [sq_nonneg x, le_abs_self p, abs_nonneg p])
    have ha2 : 2 * p * (p - 1) * x ^ 2 / (1 + x ^ 2) ^ 2 ≤ 4 * p₀ := (div_le_iff₀
      (sq_pos_of_pos hqp)).mpr (by
        have hle : p * (p - 1) ≤ p₀ * 2 := (le_abs_self _).trans ((abs_mul p _).le.trans
          (mul_le_mul hpabs.le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hp₀_pos.le))
        have hx2 : x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
        nlinarith [hp₀_pos.le, sq_nonneg x])
    have hterm1 : (σ ^ 2 / 2) * (2 * p * ((1 + x ^ 2) ^ p / (1 + x ^ 2)) +
        4 * p * (p - 1) * x ^ 2 * ((1 + x ^ 2) ^ p / (1 + x ^ 2) ^ 2)) ≤
        5 * σ ^ 2 * p₀ * (1 + x ^ 2) ^ p := by
      have hs := add_le_add ha1 ha2
      calc _ = σ ^ 2 * (p / (1 + x ^ 2) + 2 * p * (p - 1) * x ^ 2 / (1 + x ^ 2) ^ 2) *
                (1 + x ^ 2) ^ p := by ring
        _ ≤ σ ^ 2 * (p₀ + 4 * p₀) * (1 + x ^ 2) ^ p := by gcongr
        _ = 5 * σ ^ 2 * p₀ * (1 + x ^ 2) ^ p := by ring
    have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h2x2 : 2 * |x| ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_abs x]
    have hμ' : |μ x| ≤ c₀ + c₁ * |x| := (hμ x).trans
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x)))
    have hnum : μ x * (2 * p * x) ≤ p₀ * (c₀ + 2 * c₁) * (1 + x ^ 2) := by
      have hpr : μ x * (2 * p * x) ≤ |μ x| * (2 * p₀ * |x|) := (le_abs_self _).trans_eq
        (by rw [abs_mul, abs_mul, abs_mul, hpabs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
      have h1' : |μ x| * (2 * p₀ * |x|) ≤ (c₀ + c₁ * |x|) * (2 * p₀ * |x|) := by gcongr
      have h3 : p₀ * (c₀ * (2 * |x|) + c₁ * (2 * |x| ^ 2)) ≤
          p₀ * (c₀ * (1 + x ^ 2) + c₁ * (2 * (1 + x ^ 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2x (le_max_right _ _))
          (mul_le_mul_of_nonneg_left h2x2 (le_max_right _ _))) hp₀_pos.le
      linarith
    have hterm2 : μ x * (2 * p * x * ((1 + x ^ 2) ^ p / (1 + x ^ 2))) ≤
        p₀ * (c₀ + 2 * c₁) * (1 + x ^ 2) ^ p := by
      calc _ = (μ x * (2 * p * x) / (1 + x ^ 2)) * (1 + x ^ 2) ^ p := by ring
        _ ≤ (p₀ * (c₀ + 2 * c₁)) * (1 + x ^ 2) ^ p := by gcongr; exact (div_le_iff₀ hqp).mpr hnum
    have hp₀_mul : p₀ * (5 * σ ^ 2 + c₀ + 2 * c₁) ≤ α / 2 := by
      nlinarith [(le_div_iff₀ hD_pos).mp (min_le_right 1 ((α / 2) / D)), hp₀_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hcd_dec, hgen_dec⟩ := hq (-p₀) (by rw [abs_neg, abs_of_pos hp₀_pos])
  obtain ⟨hcd_grow, hgen_grow⟩ := hq p₀ (abs_of_pos hp₀_pos)
  exact ⟨p₀, hp₀_pos, p₀, hp₀_pos, hcd_dec, hcd_grow, hgen_dec, hgen_grow⟩

private noncomputable def homOrderOneOp (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (x : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 * α / σ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (-(2 * μ x / σ ^ 2)) • (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
private lemma continuous_homOrderOneOp (σ : ℝ) {μ : ℝ → ℝ} (hμ : Continuous μ) (α : ℝ) :
    Continuous (homOrderOneOp σ μ α) :=
  continuous_const.add (((continuous_const.mul hμ).div_const (σ ^ 2)).neg.smul continuous_const)
private lemma homOrderOneOp_apply (σ : ℝ) (μ : ℝ → ℝ) (α : ℝ) (x : ℝ) (p : ℝ × ℝ) :
    homOrderOneOp σ μ α x p = (p.2, (2 * α / σ ^ 2) * p.1 - (2 * μ x / σ ^ 2) * p.2) := by
  ext <;> simp [homOrderOneOp]; ring

/-- Cauchy uniqueness for $\mathcal{L}_\alpha[u] = 0$. -/
theorem eq_zero_of_discountedGenerator_eq_zero_of_init {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    {x₀ : ℝ} (hσ : 0 < σ) (hμ : Continuous μ) (hu : ContDiff ℝ 2 u)
    (hode : ∀ x, discountedGenerator σ μ α u x = 0) (hx₀ : u x₀ = 0) (hdx₀ : deriv u x₀ = 0) :
    ∀ x, u x = 0 := fun x ↦ by
  have hp := eq_linearPropagator_apply (continuous_homOrderOneOp σ hμ α)
    (w := fun y ↦ (u y, deriv u y)) (fun y ↦ by
      rw [homOrderOneOp_apply, ← discountedGenerator_eq_zero_deriv2 hσ hode y]
      exact (hu.differentiable two_ne_zero y).hasDerivAt.prodMk
        (hu.differentiable_deriv_two y).hasDerivAt) x x₀
  rw [hx₀, hdx₀, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at hp; exact congrArg Prod.fst hp

/-- Two-dimensional Wronskian basis theorem for $\mathcal{L}_\alpha[u] = 0$. -/
theorem eq_linComb_of_discountedGenerator_eq_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η u : ℝ → ℝ} {x₀ : ℝ} (hσ : 0 < σ) (hμ : Continuous μ)
    (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    (hφ_ode : ∀ x, discountedGenerator σ μ α φ x = 0)
    (hη_ode : ∀ x, discountedGenerator σ μ α η x = 0)
    (hu_ode : ∀ x, discountedGenerator σ μ α u x = 0) (hW : wronskian φ η x₀ ≠ 0) :
    ∃ c₁ c₂ : ℝ, ∀ x, u x = c₁ * φ x + c₂ * η x := by
  set W₀ := wronskian φ η x₀ with hW₀
  let c₁ := (u x₀ * deriv η x₀ - deriv u x₀ * η x₀) / W₀
  let c₂ := (φ x₀ * deriv u x₀ - deriv φ x₀ * u x₀) / W₀
  let g : ℝ → ℝ := fun z ↦ c₁ * φ z + c₂ * η z
  have hg_cd : ContDiff ℝ 2 g := (contDiff_const.mul hφ).add (contDiff_const.mul hη)
  have hdg : HasDerivAt g (c₁ * deriv φ x₀ + c₂ * deriv η x₀) x₀ :=
    ((hφ.differentiable two_ne_zero x₀).hasDerivAt.const_mul c₁).add
      ((hη.differentiable two_ne_zero x₀).hasDerivAt.const_mul c₂)
  refine ⟨c₁, c₂, fun x ↦ sub_eq_zero.mp (eq_zero_of_discountedGenerator_eq_zero_of_init hσ hμ
    (hu.sub hg_cd) (fun y ↦ by
      change discountedGenerator σ μ α (u - g) y = 0
      rw [discountedGenerator_sub hu hg_cd y, discountedGenerator_linComb hφ hη y,
        hu_ode y, hφ_ode y, hη_ode y]; ring)
    (by change u x₀ - g x₀ = 0; simp only [g, c₁, c₂]; field_simp [hW]; rw [hW₀, wronskian_apply]
        ring)
    (by
      change deriv (u - g) x₀ = 0
      rw [((hu.differentiable two_ne_zero x₀).hasDerivAt.sub hdg).deriv]
      dsimp [c₁, c₂]; field_simp [hW]; rw [hW₀, wronskian_apply]; ring) x)⟩

/-- Phragmén–Lindelöf decay and uniqueness on $[x_0, \infty)$ under a linear drift bound. -/
theorem phragmen_lindelof_Ici {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (hu : ContDiff ℝ 2 u) (hode : ∀ x, discountedGenerator σ μ α u x = 0) (x₀ : ℝ)
    (hbdd : ∃ M, ∀ x ≥ x₀, |u x| ≤ M) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ x ≥ x₀, |u x| ≤ |u x₀| * ((1 + x ^ 2) / (1 + x₀ ^ 2)) ^ (-γ)) ∧
      Tendsto u atTop (𝓝 0) ∧ (u x₀ = 0 → ∀ x, u x = 0) := by
  obtain ⟨γ, hγ, δ, hδ, hcd_dec, hcd_grow, hgen_dec, hgen_grow⟩ :=
    exists_polynomial_barriers_discountedGenerator (σ := σ) hα hlin
  rcases hbdd with ⟨M, hM⟩; let M' := max M 0 + 1
  have hbound : ∀ x ≥ x₀, |u x| ≤ |u x₀| * ((1 + x ^ 2) / (1 + x₀ ^ 2)) ^ (-γ) := fun x hx ↦ by
    have hq : ∀ z : ℝ, (0 : ℝ) < 1 + z ^ 2 := fun z ↦ by positivity
    rw [Real.div_rpow (hq x).le (hq x₀).le (-γ)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c₀ := |u x₀| / (1 + x₀ ^ 2) ^ (-γ); let ε' := ε / (1 + x ^ 2) ^ δ
    have hc₀ : 0 ≤ c₀ := by positivity
    have hε' : 0 < ε' := div_pos hε (Real.rpow_pos_of_pos (hq x) δ)
    let K' := (M' / ε') ^ (1 / δ); let R' := max x K'
    have hK'R2 : K' ≤ 1 + R' ^ 2 := by
      rcases le_or_gt K' 1 with h1 | h1 <;> nlinarith [sq_nonneg R', le_max_right x K']
    have h1 : K' ^ δ = M' / ε' := by
      dsimp [K']; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
    have hR'_grow : M ≤ ε' * (1 + R' ^ 2) ^ δ := (by linarith [le_max_left M 0] : M ≤ M').trans
      (((div_le_iff₀ hε').mp (h1 ▸ Real.rpow_le_rpow (by positivity) hK'R2 hδ.le)).trans_eq
        (mul_comm _ _))
    let B : ℝ → ℝ := fun z ↦ c₀ * (1 + z ^ 2) ^ (-γ) + ε' * (1 + z ^ 2) ^ δ
    refine (abs_le_of_dirichlet_barrier (B := B) (hx.trans (le_max_left _ _)) hα hu
      ((contDiff_const.mul hcd_dec).add (contDiff_const.mul hcd_grow))
      (by dsimp [B, c₀]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hq x₀) (-γ)).ne']
          linarith [mul_pos hε' (Real.rpow_pos_of_pos (hq x₀) δ)])
      (by dsimp [B]; linarith [hM R' (hx.trans (le_max_left _ _)),
            mul_nonneg hc₀ (Real.rpow_pos_of_pos (hq R') (-γ)).le, hR'_grow])
      hode (fun y ↦ by dsimp [B]; rw [discountedGenerator_linComb hcd_dec hcd_grow y]
                       nlinarith [mul_le_mul_of_nonneg_left (hgen_dec y).1 hc₀,
                         mul_le_mul_of_nonneg_left (hgen_grow y).1 hε'.le,
                         (hgen_dec y).2, (hgen_grow y).2])
      ⟨hx, le_max_left _ _⟩).trans_eq (by
        dsimp [B, c₀, ε']; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hq x) δ).ne']; ring)
  have htend : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [Ici_mem_atTop x₀] with x hx; simpa [Real.norm_eq_abs] using hbound x hx)
      (by simpa using ((tendsto_rpow_neg_atTop hγ).comp ((tendsto_atTop_add_const_left atTop 1
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atTop_div_const
          (by positivity : 0 < 1 + x₀ ^ 2))).const_mul |u x₀|)
  refine ⟨⟨γ, hγ, hbound⟩, htend, fun h0 ↦ ?_⟩
  have hvan : ∀ y ≥ x₀, u y = 0 := fun y hy ↦ abs_nonpos_iff.mp (by simpa [h0] using hbound y hy)
  have hev : u =ᶠ[𝓝 (x₀ + 1)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : x₀ < x₀ + 1)] with y hy using hvan y hy.out.le
  exact eq_zero_of_discountedGenerator_eq_zero_of_init hσ hμ hu hode
    (hvan (x₀ + 1) (by linarith)) (by rw [hev.deriv_eq, deriv_const])

/-- Phragmén–Lindelöf decay and uniqueness on $(-\infty, x_0]$ under a linear drift bound. -/
theorem phragmen_lindelof_Iic {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (hu : ContDiff ℝ 2 u) (hode : ∀ x, discountedGenerator σ μ α u x = 0) (x₀ : ℝ)
    (hbdd : ∃ M, ∀ x ≤ x₀, |u x| ≤ M) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ x ≤ x₀, |u x| ≤ |u x₀| * ((1 + x ^ 2) / (1 + x₀ ^ 2)) ^ (-γ)) ∧
      Tendsto u atBot (𝓝 0) ∧ (u x₀ = 0 → ∀ x, u x = 0) := by
  let μ_rev : ℝ → ℝ := fun y ↦ -μ (-y); let u_rev : ℝ → ℝ := fun y ↦ u (-y)
  obtain ⟨⟨γ, hγ, hdec⟩, htend, hzero⟩ :=
    phragmen_lindelof_Ici hσ hα (hμ.comp continuous_neg).neg
      (let ⟨C₀, C₁, h⟩ := hlin; ⟨C₀, C₁, fun y ↦ by simpa [μ_rev] using h (-y)⟩)
      (hu.comp contDiff_neg) (fun y ↦ by
        change discountedGenerator σ (fun z ↦ -μ (-z)) α (fun z ↦ u (-z)) y = 0
        rw [discountedGenerator_comp_neg σ μ α hu y, hode (-y)])
      (-x₀) (let ⟨M, hM⟩ := hbdd; ⟨M, fun y hy ↦ hM (-y) (by linarith)⟩)
  exact ⟨⟨γ, hγ, fun x hx ↦ by simpa [u_rev] using hdec (-x) (by linarith)⟩,
    by simpa [u_rev, Function.comp_def] using htend.comp tendsto_neg_atBot_atTop,
    fun h0 x ↦ by simpa [u_rev] using hzero (by simpa [u_rev] using h0) (-x)⟩

/-- Any globally bounded $C^2$ solution of $\mathcal{L}_\alpha[u] = 0$ vanishes identically under
a linear drift bound on $\mu$. -/
theorem eq_zero_of_bounded_of_discountedGenerator_eq_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {u : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|) (hu : ContDiff ℝ 2 u)
    (hbdd : Bornology.IsBounded (range u)) (hode : ∀ x, discountedGenerator σ μ α u x = 0) :
    ∀ x, u x = 0 := fun x ↦ by
  obtain ⟨M, hMu⟩ := abs_le_of_bounded hbdd
  have htop := (phragmen_lindelof_Ici hσ hα hμ hlin hu hode 0 ⟨M, fun y _ ↦ hMu y⟩).2.1
  have hbot := (phragmen_lindelof_Iic hσ hα hμ hlin hu hode 0 ⟨M, fun y _ ↦ hMu y⟩).2.1
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htop ε hε
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp (hbot.comp tendsto_neg_atTop_atBot) ε hε
  let R := max (|x| + 1) (max R₁ R₂)
  have hx_in : x ∈ Icc (-R) R := ⟨by linarith [le_max_left (|x| + 1) (max R₁ R₂), neg_abs_le x],
    by linarith [le_max_left (|x| + 1) (max R₁ R₂), le_abs_self x]⟩
  exact abs_le_of_dirichlet_barrier (by linarith [hx_in.1, hx_in.2]) hα hu contDiff_const
    (by simpa [Real.dist_eq] using (hR₂ R ((le_max_right R₁ R₂).trans (le_max_right _ _))).le)
    (by simpa [Real.dist_eq] using (hR₁ R ((le_max_left R₁ R₂).trans (le_max_right _ _))).le)
    hode (fun _ ↦ by rw [discountedGenerator_const]; nlinarith) hx_in

private lemma no_interior_bump_atTop {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hu_cd : ContDiff ℝ 2 u) (hu_ode : ∀ y, discountedGenerator σ μ α u y = 0)
    (hu_top : Tendsto u atTop (𝓝 0)) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hpos : 0 < u x₂) (hlt : u x₁ < u x₂) : False := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hu_top (u x₂ / 2) (half_pos hpos)
  let R := max (x₂ + 1) R₀; have hx₂R : x₂ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr := hR₀ R (le_max_right _ _); rw [Real.dist_eq, sub_zero] at hr
  exact interior_max_lt_contradiction hα hu_cd hu_ode (hx.trans hx₂R).le ⟨hx.le, hx₂R.le⟩
    hpos hlt (by linarith [le_abs_self (u R)])

private lemma satisfiesHomogeneousBoundaryODE_scale {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    SatisfiesHomogeneousBoundaryODE σ μ α (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) := by
  rw [satisfiesHomogeneousBoundaryODE_iff] at h ⊢
  rcases h with ⟨hφ_cd, hη_cd, hφ_ode, hη_ode, hW, hφ_top, hη_bot⟩
  refine ⟨contDiff_const.mul hφ_cd, contDiff_const.mul hη_cd,
    fun x ↦ by rw [discountedGenerator_const_mul, hφ_ode x, mul_zero],
    fun x ↦ by rw [discountedGenerator_const_mul, hη_ode x, mul_zero],
    fun x ↦ ?_, by simpa using hφ_top.const_mul c₁, by simpa using hη_bot.const_mul c₂⟩
  rw [wronskian_apply, deriv_const_mul_field, deriv_const_mul_field,
    show c₁ * φ x * (c₂ * deriv η x) - c₁ * deriv φ x * (c₂ * η x) =
      c₁ * c₂ * (φ x * deriv η x - deriv φ x * η x) by ring]
  exact mul_ne_zero (mul_ne_zero hc₁ hc₂) (by simpa [wronskian_apply] using hW x)

/-- Reflection symmetry $x \mapsto -x$ for `SatisfiesHomogeneousBoundaryODE`. -/
theorem satisfiesHomogeneousBoundaryODE_reflect {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    SatisfiesHomogeneousBoundaryODE σ (fun y ↦ -μ (-y)) α (fun y ↦ η (-y)) (fun y ↦ φ (-y)) := by
  rw [satisfiesHomogeneousBoundaryODE_iff] at h ⊢
  rcases h with ⟨hφ_cd, hη_cd, hφ_ode, hη_ode, hW, hφ_top, hη_bot⟩
  refine ⟨hη_cd.comp contDiff_neg, hφ_cd.comp contDiff_neg,
    fun x ↦ by rw [discountedGenerator_comp_neg σ μ α hη_cd x, hη_ode (-x)],
    fun x ↦ by rw [discountedGenerator_comp_neg σ μ α hφ_cd x, hφ_ode (-x)],
    fun x ↦ ?_, hη_bot.comp tendsto_neg_atTop_atBot, hφ_top.comp tendsto_neg_atBot_atTop⟩
  rw [wronskian_apply, deriv_comp_neg_apply (hη_cd.differentiable two_ne_zero) x,
    deriv_comp_neg_apply (hφ_cd.differentiable two_ne_zero) x]
  have hwx := hW (-x); rw [wronskian_apply] at hwx; convert hwx using 1; ring

/-- Under `SatisfiesHomogeneousBoundaryODE`, $\varphi$ never vanishes. -/
theorem SatisfiesHomogeneousBoundaryODE.phi_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hα : 0 < α) (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x₀ : ℝ) : φ x₀ ≠ 0 := by
  rcases satisfiesHomogeneousBoundaryODE_iff.mp h with ⟨hφ_cd, -, hφ_ode, -, hW, hφ_top, -⟩
  intro hx₀
  have hd_ne : deriv φ x₀ ≠ 0 := fun hd0 ↦ hW x₀ (by rw [wronskian_apply, hx₀, hd0]; ring)
  by_cases hall : ∀ x > x₀, φ x = 0
  · refine hd_ne (tendsto_nhds_unique
      (hφ_cd.differentiable two_ne_zero x₀).hasDerivAt.tendsto_slope_zero_right
      (tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [hx₀, hall (x₀ + t) (by linarith)]))
  · push Not at hall; rcases hall with ⟨x₁, hx₁, hφx₁⟩
    rcases lt_or_gt_of_ne hφx₁ with hlt | hgt
    · exact no_interior_bump_atTop (σ := σ) (μ := μ) (u := -φ) hα hφ_cd.neg
        (fun y ↦ by rw [discountedGenerator_neg, hφ_ode y, neg_zero])
        (by simpa [Pi.neg_def] using hφ_top.neg) hx₁ (by simp [hlt]) (by simp [hx₀, hlt])
    · exact no_interior_bump_atTop (σ := σ) (μ := μ) hα hφ_cd hφ_ode hφ_top hx₁ hgt (by linarith)

/-- If $\varphi(0) > 0$, then $\varphi(x) > 0$ and $\varphi'(x) < 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.phi_pos_and_deriv_neg {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (x : ℝ) :
    0 < φ x ∧ deriv φ x < 0 := by
  have hne := h.phi_ne_zero hα
  rcases satisfiesHomogeneousBoundaryODE_iff.mp h with ⟨hφ_cd, -, hφ_ode, -, -, hφ_top, -⟩
  have hpos : ∀ y, 0 < φ y := fun y ↦ by
    by_contra! hy
    rcases isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
      hφ_cd.continuous.continuousOn ⟨(lt_of_le_of_ne hy (hne y)).le, hφ0.le⟩ with ⟨z, -, hz⟩
    exact hne z hz
  refine ⟨hpos x, ?_⟩; by_contra! hdx
  have hex : ∃ x₁, 0 < deriv φ x₁ := by
    rcases eq_or_lt_of_le hdx with hd0 | hd_pos
    · have h0 := hφ_ode x; rw [discountedGenerator_apply, ← hd0, mul_zero, add_zero] at h0
      obtain ⟨t, -, hlt⟩ := exists_lt_add_of_deriv_pos (hφ_cd.differentiable_deriv_two x)
        (pos_of_mul_pos_right (by linarith [mul_pos hα (hpos x)])
          (half_pos (sq_pos_of_pos hσ)).le) 1 zero_lt_one
      exact ⟨x + t, by linarith⟩
    · exact ⟨x, hd_pos⟩
  rcases hex with ⟨x₁, hx₁⟩
  obtain ⟨t, ht_in, hgt⟩ := exists_lt_add_of_deriv_pos (hφ_cd.differentiable two_ne_zero x₁)
    hx₁ 1 zero_lt_one
  exact no_interior_bump_atTop (σ := σ) (μ := μ) hα hφ_cd hφ_ode hφ_top (x₂ := x₁ + t)
    (by linarith [ht_in.1]) (hpos (x₁ + t)) hgt

/-- Strict opposite signs $\varphi(x) \varphi'(x) < 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.phi_mul_deriv_phi_neg {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) : φ x * deriv φ x < 0 := by
  rcases lt_or_gt_of_ne (h.phi_ne_zero hα 0) with hneg | hpos
  · have h' := (satisfiesHomogeneousBoundaryODE_scale (c₁ := -1) (c₂ := 1)
      (by norm_num) one_ne_zero h).phi_pos_and_deriv_neg hσ hα (by linarith) x
    rw [deriv_const_mul_field] at h'; nlinarith [h'.1, h'.2]
  · have h' := h.phi_pos_and_deriv_neg hσ hα hpos x; nlinarith [h'.1, h'.2]

/-- $\varphi'(x) \neq 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.deriv_phi_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) : deriv φ x ≠ 0 :=
  fun hd0 ↦ lt_irrefl 0 (by simpa [hd0] using h.phi_mul_deriv_phi_neg hσ hα x)

/-- Under `SatisfiesHomogeneousBoundaryODE`, $\eta$ never vanishes. -/
theorem SatisfiesHomogeneousBoundaryODE.eta_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hα : 0 < α) (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) : η x ≠ 0 := by
  simpa using (satisfiesHomogeneousBoundaryODE_reflect h).phi_ne_zero hα (-x)

/-- If $\eta(0) > 0$, then $\eta(x) > 0$ and $\eta'(x) > 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.eta_pos_and_deriv_pos {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hη0 : 0 < η 0) (x : ℝ) :
    0 < η x ∧ 0 < deriv η x := by
  have href := (satisfiesHomogeneousBoundaryODE_reflect h).phi_pos_and_deriv_neg hσ hα
    (by simpa using hη0) (-x)
  rw [deriv_comp_neg_apply ((satisfiesHomogeneousBoundaryODE_iff.mp h).2.1.differentiable
    two_ne_zero) (-x), neg_neg] at href; exact ⟨href.1, neg_lt_zero.mp href.2⟩

/-- Strict matching signs $\eta(x) \eta'(x) > 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.eta_mul_deriv_eta_pos {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) : 0 < η x * deriv η x := by
  have href := (satisfiesHomogeneousBoundaryODE_reflect h).phi_mul_deriv_phi_neg hσ hα (-x)
  rw [deriv_comp_neg_apply ((satisfiesHomogeneousBoundaryODE_iff.mp h).2.1.differentiable
    two_ne_zero) (-x), neg_neg] at href; linarith

/-- $\eta'(x) \neq 0$ for all $x \in \mathbb{R}$. -/
theorem SatisfiesHomogeneousBoundaryODE.deriv_eta_ne_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) : deriv η x ≠ 0 :=
  fun hd0 ↦ lt_irrefl 0 (by simpa [hd0] using h.eta_mul_deriv_eta_pos hσ hα x)

/-- Under a linear drift bound on $\mu$, $|\eta(x)| \to +\infty$ as $x \to +\infty$. -/
theorem SatisfiesHomogeneousBoundaryODE.tendsto_abs_eta_atTop {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) : Tendsto (fun x ↦ |η x|) atTop atTop := by
  have hcase : ∀ η' : ℝ → ℝ, SatisfiesHomogeneousBoundaryODE σ μ α φ η' → 0 < η' 0 →
      Tendsto (fun x ↦ |η' x|) atTop atTop := fun η' h' hη'0 ↦ by
    have hpos := h'.eta_pos_and_deriv_pos hσ hα hη'0
    have hmono := (strictMono_of_deriv_pos fun x ↦ (hpos x).2).monotone
    rw [show (fun x ↦ |η' x|) = η' from funext fun x ↦ abs_of_pos (hpos x).1, Filter.tendsto_atTop]
    intro B; by_contra! hnot
    have hlt : ∀ x, η' x < B := fun x ↦ by
      by_contra!; obtain ⟨y, hyx, hy⟩ := hnot.forall_exists_of_atTop x; linarith [hmono hyx]
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp
      (phragmen_lindelof_Ici hσ hα hμ hlin (satisfiesHomogeneousBoundaryODE_iff.mp h').2.1
        (satisfiesHomogeneousBoundaryODE_iff.mp h').2.2.2.1 0
        ⟨B, fun x _ ↦ by rw [abs_of_pos (hpos x).1]; exact (hlt x).le⟩).2.1
      (η' 0 / 2) (half_pos hη'0)
    have h1 := hR (max R 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos (max R 0)).1] at h1
    linarith [hmono (le_max_right R 0)]
  rcases lt_or_gt_of_ne (h.eta_ne_zero hα 0) with hneg | hpos
  · have hs := satisfiesHomogeneousBoundaryODE_scale one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) h
    rw [show (fun x ↦ 1 * φ x) = φ from funext fun _ ↦ one_mul _,
      show (fun x ↦ (-1 : ℝ) * η x) = fun x ↦ -η x from funext fun _ ↦ by ring] at hs
    simpa using hcase (fun x ↦ -η x) hs (by linarith)
  · exact hcase η h hpos

/-- Under a linear drift bound on $\mu$, $|\varphi(x)| \to +\infty$ as $x \to -\infty$. -/
theorem SatisfiesHomogeneousBoundaryODE.tendsto_abs_phi_atBot {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) : Tendsto (fun x ↦ |φ x|) atBot atTop := by
  rcases hlin with ⟨C₀, C₁, hm⟩
  simpa [Function.comp_def] using
    ((satisfiesHomogeneousBoundaryODE_reflect h).tendsto_abs_eta_atTop hσ hα
      (hμ.comp continuous_neg).neg ⟨C₀, C₁, fun y ↦ by simpa using hm (-y)⟩).comp
      tendsto_neg_atBot_atTop

/-- Any $C^2$ solution $u$ of $\mathcal{L}_\alpha[u] = 0$ decaying at $+\infty$ is a scalar
multiple of $\varphi$. -/
theorem SatisfiesHomogeneousBoundaryODE.eq_const_mul_phi_of_tendsto_atTop {σ : ℝ} {μ : ℝ → ℝ}
    {α : ℝ} {φ η u : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hu_cd : ContDiff ℝ 2 u)
    (hu_ode : ∀ x, discountedGenerator σ μ α u x = 0) (hu_top : Tendsto u atTop (𝓝 0)) :
    ∃ c : ℝ, u = fun x ↦ c * φ x := by
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp h
  obtain ⟨c₁, c₂, hcomb⟩ := eq_linComb_of_discountedGenerator_eq_zero hσ hμ
    hiff.1 hiff.2.1 hu_cd hiff.2.2.1 hiff.2.2.2.1 hu_ode (hiff.2.2.2.2.1 0)
  have hc₂ : c₂ = 0 := by
    by_contra hc₂_ne
    have hη_top : Tendsto η atTop (𝓝 0) := by
      have hlim : Tendsto (fun x ↦ c₂ * η x) atTop (𝓝 0) := by
        rw [show (fun x ↦ c₂ * η x) = fun x ↦ u x - c₁ * φ x from
          funext fun x ↦ by linarith [hcomb x]]
        simpa using hu_top.sub (hiff.2.2.2.2.2.1.const_mul c₁)
      simpa [hc₂_ne] using hlim.const_mul c₂⁻¹
    have habs_mono : ∀ x ≥ 0, |η 0| ≤ |η x| := fun x hx ↦ by
      rcases lt_or_gt_of_ne (h.eta_ne_zero hα 0) with hneg | hpos
      · have h' := (satisfiesHomogeneousBoundaryODE_scale one_ne_zero
          (by norm_num : (-1 : ℝ) ≠ 0) h).eta_pos_and_deriv_pos hσ hα (by linarith)
        have hle := (strictMono_of_deriv_pos fun y ↦ (h' y).2).monotone hx
        rw [abs_of_neg hneg, abs_of_neg (by linarith [(h' x).1] : η x < 0)]; linarith
      · have hp := h.eta_pos_and_deriv_pos hσ hα hpos
        rw [abs_of_pos (hp 0).1, abs_of_pos (hp x).1]
        exact (strictMono_of_deriv_pos fun y ↦ (hp y).2).monotone hx
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hη_top (|η 0| / 2)
      (half_pos (abs_pos.mpr (h.eta_ne_zero hα 0)))
    have h1 : |η (max R 0)| < |η 0| / 2 := by
      simpa [Real.dist_eq] using hR (max R 0) (le_max_left R 0)
    linarith [habs_mono (max R 0) (le_max_right R 0), abs_nonneg (η 0)]
  exact ⟨c₁, funext fun x ↦ by simp [hcomb x, hc₂]⟩

/-- Scalar-multiple uniqueness of $(\varphi, \eta)$ solving `SatisfiesHomogeneousBoundaryODE`. -/
theorem SatisfiesHomogeneousBoundaryODE.scalar_multiple_unique {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ₁ η₁ φ₂ η₂ : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (h₁ : SatisfiesHomogeneousBoundaryODE σ μ α φ₁ η₁)
    (h₂ : SatisfiesHomogeneousBoundaryODE σ μ α φ₂ η₂) :
    (∃ c₁ ≠ 0, φ₂ = fun x ↦ c₁ * φ₁ x) ∧ (∃ c₂ ≠ 0, η₂ = fun x ↦ c₂ * η₁ x) := by
  have h₂_iff := satisfiesHomogeneousBoundaryODE_iff.mp h₂
  obtain ⟨c₁, hc₁_eq⟩ := h₁.eq_const_mul_phi_of_tendsto_atTop hσ hα hμ
    h₂_iff.1 h₂_iff.2.2.1 h₂_iff.2.2.2.2.2.1
  have href₂ := satisfiesHomogeneousBoundaryODE_iff.mp (satisfiesHomogeneousBoundaryODE_reflect h₂)
  obtain ⟨c₂, hc₂_eq⟩ := (satisfiesHomogeneousBoundaryODE_reflect h₁)
    |>.eq_const_mul_phi_of_tendsto_atTop
      hσ hα (hμ.comp continuous_neg).neg href₂.1 href₂.2.2.1 href₂.2.2.2.2.2.1
  have hη₂_eq : η₂ = fun x ↦ c₂ * η₁ x := funext fun x ↦ by simpa using congrFun hc₂_eq (-x)
  exact ⟨⟨c₁, fun hc0 ↦ h₂.phi_ne_zero hα 0 (by simp [hc₁_eq, hc0]), hc₁_eq⟩,
    ⟨c₂, fun hc0 ↦ h₂.eta_ne_zero hα 0 (by simp [hη₂_eq, hc0]), hη₂_eq⟩⟩

/-- Abel's pointwise derivative identity for `wronskian u v` of two solutions of
$\mathcal{L}_\alpha[u] = 0$. -/
theorem hasDerivAt_wronskian_of_discountedGenerator_eq_zero {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {u v : ℝ → ℝ} (hσ : 0 < σ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_ode : ∀ x, discountedGenerator σ μ α u x = 0)
    (hv_ode : ∀ x, discountedGenerator σ μ α v x = 0) (x : ℝ) :
    HasDerivAt (wronskian u v) (-(2 * μ x / σ ^ 2) * wronskian u v x) x := by
  rw [show wronskian u v = fun y ↦ u y * deriv v y - deriv u y * v y from
    funext (wronskian_apply u v)]
  refine (((hu.differentiable two_ne_zero x).hasDerivAt.mul
    (hv.differentiable_deriv_two x).hasDerivAt).sub
    ((hu.differentiable_deriv_two x).hasDerivAt.mul
      (hv.differentiable two_ne_zero x).hasDerivAt)).congr_deriv ?_
  rw [discountedGenerator_eq_zero_deriv2 hσ hu_ode x,
    discountedGenerator_eq_zero_deriv2 hσ hv_ode x]
  dsimp only; ring

/-- Integrated Abel formula for `wronskian u v` of two solutions of $\mathcal{L}_\alpha[u] = 0$.
-/
theorem wronskian_eq_exp_neg_integral_mul {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u v : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : Continuous μ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_ode : ∀ x, discountedGenerator σ μ α u x = 0)
    (hv_ode : ∀ x, discountedGenerator σ μ α v x = 0) (x₀ x : ℝ) :
    wronskian u v x = Real.exp (-∫ s in x₀..x, 2 * μ s / σ ^ 2) * wronskian u v x₀ := by
  have hd : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt (wronskian u v)
      ((-(2 * μ s / σ ^ 2)) • wronskian u v s) univ s := fun s _ ↦
    (smul_eq_mul (a := -(2 * μ s / σ ^ 2)) (b := wronskian u v s)) ▸
      (hasDerivAt_wronskian_of_discountedGenerator_eq_zero
        hσ hu hv hu_ode hv_ode s).hasDerivWithinAt
  simpa only [smul_eq_mul, Pi.neg_apply, Pi.mul_apply, intervalIntegral.integral_neg] using
    eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      (((continuous_const.mul hμ).div_const (σ ^ 2)).neg).continuousOn
      hd (mem_univ x₀) (mem_univ x)

private lemma exists_decaying_homSolution {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ x, discountedGenerator σ μ α φ x = 0) ∧
      φ 0 = 1 ∧ deriv φ 0 < 0 ∧ Tendsto φ atTop (𝓝 0) := by
  have hsol : ∀ v₀ : ℝ × ℝ, ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x, discountedGenerator σ μ α u x = 0) ∧ u 0 = v₀.1 ∧ deriv u 0 = v₀.2 := fun v₀ ↦ by
    obtain ⟨w, ⟨hw0, hwd⟩, -⟩ := existsUnique_hasDerivAt_clm_add (continuous_homOrderOneOp σ hμ α)
      (f := fun _ ↦ (0 : ℝ × ℝ)) continuous_const 0 v₀
    let u : ℝ → ℝ := fun x ↦ (w x).1
    have hdu : ∀ x, HasDerivAt u (w x).2 x := fun x ↦ by
      have hx := hwd x; rw [add_zero, homOrderOneOp_apply] at hx; exact hx.fst
    have hdu_eq : deriv u = fun x ↦ (w x).2 := funext fun x ↦ (hdu x).deriv
    have hd2u : ∀ x, HasDerivAt (fun z ↦ (w z).2)
        ((2 * α / σ ^ 2) * u x - (2 * μ x / σ ^ 2) * deriv u x) x := fun x ↦ by
      rw [hdu_eq]; have hx := hwd x; rw [add_zero, homOrderOneOp_apply] at hx; exact hx.snd
    exact ⟨u, contDiff2_of_deriv2 hdu hd2u <| (continuous_const.mul
      (Differentiable.continuous fun x ↦ (hdu x).differentiableAt)).sub
      (((continuous_const.mul hμ).div_const _).mul
        (hdu_eq ▸ Differentiable.continuous fun x ↦ (hd2u x).differentiableAt)),
      fun x ↦ by rw [discountedGenerator_apply, hdu_eq, funext fun y ↦ (hd2u y).deriv, ← hdu_eq]
                 field_simp [pow_ne_zero 2 hσ.ne']; ring,
      congrArg Prod.fst hw0, hdu_eq ▸ congrArg Prod.snd hw0⟩
  obtain ⟨u₁, hu₁_cd, hu₁_ode, hu₁0, hdu₁0⟩ := hsol (1, 0)
  obtain ⟨u₂, hu₂_cd, hu₂_ode, hu₂0, hdu₂0⟩ := hsol (0, 1)
  dsimp only at hu₁0 hdu₁0 hu₂0 hdu₂0
  have hgt_near_zero : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u →
      (∀ x, discountedGenerator σ μ α u x = 0) → u 0 = 1 → deriv u 0 = 0 →
      ∀ b > 0, ∃ t ∈ Ioo 0 b, 1 < u t := fun u hcd hode hu0 hdu0 b hb ↦ by
    have hd2_0 : 0 < deriv (deriv u) 0 := by
      have h0 := hode 0; rw [discountedGenerator_apply, hdu0, hu0] at h0
      nlinarith [half_pos (sq_pos_of_pos hσ)]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hcd.differentiable_deriv_two 0).hasDerivAt.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds hd2_0)))
    let t := min δ b / 2; have ht_pos : 0 < t := half_pos (lt_min hδ_pos hb)
    obtain ⟨c, ⟨hc0, hct⟩, hcmvt⟩ := exists_deriv_eq_slope u ht_pos hcd.continuous.continuousOn
      (hcd.differentiable two_ne_zero).differentiableOn
    have hsl := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact hct.trans ((half_lt_self (lt_min hδ_pos hb)).trans_le (min_le_left _ _))) hc0
    rw [zero_add, hdu0, sub_zero, smul_eq_mul] at hsl
    have hdc := pos_of_mul_pos_right hsl (inv_nonneg.mpr hc0.le); rw [hu0, sub_zero] at hcmvt
    exact ⟨t, ⟨ht_pos, (half_lt_self (lt_min hδ_pos hb)).trans_le (min_le_right _ _)⟩,
      by nlinarith [(eq_div_iff ht_pos.ne').mp hcmvt]⟩
  have hu₂_pos : ∀ x > 0, 0 < u₂ x := fun x hx ↦ by
    by_contra! hle
    have hall := dirichlet_nonpos_of_discountedGenerator_nonneg (σ := σ) (μ := μ) hx.le hα hu₂_cd
      hu₂0.le hle (fun y _ ↦ (hu₂_ode y).ge)
    obtain ⟨t, ht_m, hlt⟩ := exists_lt_add_of_deriv_pos (hu₂_cd.differentiable two_ne_zero 0)
      (by linarith) x hx
    rw [zero_add] at hlt; linarith [hall t ⟨ht_m.1.le, ht_m.2.le⟩]
  have hu₁_pos : ∀ x ≥ 0, 0 < u₁ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos; · linarith
    by_contra! hle
    rcases isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr hx_pos.le)
      (left_mem_Icc.mpr hx_pos.le) hu₁_cd.continuous.continuousOn ⟨hle, by linarith⟩ with
      ⟨R₁, hR₁, hu₁R₁⟩
    obtain ⟨t, ht_in, hgt⟩ := hgt_near_zero u₁ hu₁_cd hu₁_ode hu₁0 hdu₁0 R₁
      (lt_of_le_of_ne hR₁.1 fun he ↦ by subst he; linarith)
    exact interior_max_lt_contradiction hα hu₁_cd hu₁_ode hR₁.1 ⟨ht_in.1.le, ht_in.2.le⟩
      (zero_lt_one.trans hgt) (by linarith) (by linarith)
  have hW_pos : ∀ x, 0 < wronskian u₁ u₂ x := fun x ↦ by
    rw [wronskian_eq_exp_neg_integral_mul hσ hμ hu₁_cd hu₂_cd hu₁_ode hu₂_ode 0 x,
      wronskian_apply, hu₁0, hdu₂0, hdu₁0, hu₂0]; simpa using Real.exp_pos _
  let r : ℝ → ℝ := fun x ↦ u₁ x / u₂ x
  have hr_anti : StrictAntiOn r (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (hu₁_cd.continuous.continuousOn.div hu₂_cd.continuous.continuousOn
      fun x hx ↦ (hu₂_pos x hx).ne') fun x hx ↦ by
    rw [interior_Ioi] at hx
    have hd := (((hu₁_cd.differentiable two_ne_zero x).hasDerivAt).div
      ((hu₂_cd.differentiable two_ne_zero x).hasDerivAt) (hu₂_pos x hx).ne').congr_deriv
      (show (deriv u₁ x * u₂ x - u₁ x * deriv u₂ x) / u₂ x ^ 2 =
        -(wronskian u₁ u₂ x) / u₂ x ^ 2 by rw [wronskian_apply]; ring)
    change deriv (fun y ↦ u₁ y / u₂ y) x < 0
    rw [show (fun y ↦ u₁ y / u₂ y) = u₁ / u₂ from rfl, hd.deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hW_pos x)) (sq_pos_of_pos (hu₂_pos x hx))
  let c_plus : ℝ := ⨅ t : Ici (1 : ℝ), r t
  have hr_tend : Tendsto r atTop (𝓝 c_plus) := TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici
    (hr_anti.antitoneOn.mono (Ici_subset_Ioi.mpr zero_lt_one))
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hu₁_pos x (by linarith [mem_Ici.mp hx])).le
             (hu₂_pos x (lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx))).le⟩
  let φ : ℝ → ℝ := fun y ↦ u₁ y - c_plus * u₂ y
  have hφ_cd : ContDiff ℝ 2 φ := hu₁_cd.sub (contDiff_const.mul hu₂_cd)
  have hφ_ode : ∀ x, discountedGenerator σ μ α φ x = 0 := fun x ↦ by
    rw [show φ = fun y ↦ 1 * u₁ y + (-c_plus) * u₂ y from funext fun _ ↦ by ring,
      discountedGenerator_linComb hu₁_cd hu₂_cd x, hu₁_ode x, hu₂_ode x]; ring
  have hφ0 : φ 0 = 1 := by simp [φ, hu₁0, hu₂0]
  have hφ_bounds : ∀ y ≥ 0, 0 ≤ φ y ∧ φ y ≤ 1 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hy_pos; · simp [hφ0]
    have hlim : Tendsto (fun R ↦ u₁ y - r R * u₂ y) atTop (𝓝 (φ y)) := by
      simpa [φ] using (tendsto_const_nhds (x := u₁ y)).sub (hr_tend.mul_const (u₂ y))
    refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
    · filter_upwards [Ioi_mem_atTop y] with R hR
      have h2 := hu₂_pos y hy_pos; have hlt := hr_anti hy_pos (hy_pos.trans hR) hR
      rw [show u₁ y - r R * u₂ y = u₂ y * (r y - r R) by dsimp [r]; field_simp [h2.ne']]
      nlinarith
    · filter_upwards [Ioi_mem_atTop y] with R hR
      let φR : ℝ → ℝ := fun z ↦ u₁ z - r R * u₂ z
      have hφR_cd : ContDiff ℝ 2 φR := hu₁_cd.sub (contDiff_const.mul hu₂_cd)
      have hle := dirichlet_nonpos_of_discountedGenerator_nonneg (σ := σ) (μ := μ)
        (u := φR - fun _ ↦ (1 : ℝ)) (hy_pos.trans hR).le hα (hφR_cd.sub contDiff_const)
        (by simp [φR, hu₁0, hu₂0])
        (by simp [φR, r, div_mul_cancel₀ _ (hu₂_pos R (hy_pos.trans hR)).ne'])
        (fun z _ ↦ by
          rw [discountedGenerator_sub hφR_cd contDiff_const z,
            show φR = fun w ↦ 1 * u₁ w + (-r R) * u₂ w from funext fun _ ↦ by ring,
            discountedGenerator_linComb hu₁_cd hu₂_cd z, hu₁_ode z, hu₂_ode z,
            discountedGenerator_const]; linarith) y ⟨hy_pos.le, hR.out.le⟩
      simp only [φR, Pi.sub_apply] at hle; linarith
  have hφ_top : Tendsto φ atTop (𝓝 0) :=
    (phragmen_lindelof_Ici hσ hα hμ hlin hφ_cd hφ_ode 0 ⟨1, fun y hy ↦ by
      rw [abs_of_nonneg (hφ_bounds y hy).1]; exact (hφ_bounds y hy).2⟩).2.1
  have hdφ0_neg : deriv φ 0 < 0 := lt_of_le_of_ne (by
    by_contra! hd_pos
    obtain ⟨t, ht_in, hgt⟩ := exists_lt_add_of_deriv_pos (hφ_cd.differentiable two_ne_zero 0)
      hd_pos 1 zero_lt_one
    rw [zero_add] at hgt; linarith [(hφ_bounds t ht_in.1.le).2]) fun hd0 ↦ by
    obtain ⟨t, ht_in, hgt⟩ := hgt_near_zero φ hφ_cd hφ_ode hφ0 hd0 1 zero_lt_one
    linarith [(hφ_bounds t ht_in.1.le).2]
  exact ⟨φ, hφ_cd, hφ_ode, hφ0, hdφ0_neg, hφ_top⟩

/-- Global existence of positive strictly monotone solutions $(\varphi, \eta)$ to
`SatisfiesHomogeneousBoundaryODE` with positive Wronskian under a linear drift bound on $\mu$. -/
theorem exists_satisfiesHomogeneousBoundaryODE {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|) :
    ∃ φ η : ℝ → ℝ, SatisfiesHomogeneousBoundaryODE σ μ α φ η ∧
      (∀ x, 0 < φ x) ∧ (∀ x, deriv φ x < 0) ∧
      (∀ x, 0 < η x) ∧ (∀ x, 0 < deriv η x) ∧ (∀ x, 0 < wronskian φ η x) := by
  obtain ⟨φ, hφ_cd, hφ_ode, hφ0, hdφ0, hφ_top⟩ := exists_decaying_homSolution hσ hα hμ hlin
  let μ_rev : ℝ → ℝ := fun y ↦ -μ (-y)
  obtain ⟨φ_rev, hφr_cd, hφr_ode, hφr0, hdφr0, hφr_top⟩ := exists_decaying_homSolution
    (μ := μ_rev) hσ hα (hμ.comp continuous_neg).neg
    (let ⟨C₀, C₁, hm⟩ := hlin; ⟨C₀, C₁, fun y ↦ by simpa [μ_rev] using hm (-y)⟩)
  let η : ℝ → ℝ := fun x ↦ φ_rev (-x); have hη_cd : ContDiff ℝ 2 η := hφr_cd.comp contDiff_neg
  have hη_ode : ∀ x, discountedGenerator σ μ α η x = 0 := fun x ↦ by
    have h := discountedGenerator_comp_neg σ μ_rev α hφr_cd x
    rw [show (fun y ↦ -μ_rev (-y)) = μ from funext fun y ↦ by simp [μ_rev]] at h
    exact h.trans (hφr_ode (-x))
  have hdη0 : 0 < deriv η 0 := by
    have hd := deriv_comp_neg_apply (hφr_cd.differentiable two_ne_zero) 0
    simp only [neg_zero] at hd; dsimp only [η]; linarith
  have hW_pos : ∀ x, 0 < wronskian φ η x := fun x ↦ by
    rw [wronskian_eq_exp_neg_integral_mul hσ hμ hφ_cd hη_cd hφ_ode hη_ode 0 x,
      wronskian_apply, hφ0, show η 0 = 1 by simp [η, hφr0]]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η := satisfiesHomogeneousBoundaryODE_iff.mpr
    ⟨hφ_cd, hη_cd, hφ_ode, hη_ode, fun x ↦ (hW_pos x).ne', hφ_top,
      hφr_top.comp tendsto_neg_atBot_atTop⟩
  have hφp := hhom.phi_pos_and_deriv_neg hσ hα (by linarith)
  have hηp := hhom.eta_pos_and_deriv_pos hσ hα (by simp [η, hφr0])
  exact ⟨φ, η, hhom, fun x ↦ (hφp x).1, fun x ↦ (hφp x).2,
    fun x ↦ (hηp x).1, fun x ↦ (hηp x).2, hW_pos⟩

/-- Specialization of `exists_satisfiesHomogeneousBoundaryODE` under `ContDiff ℝ 1 μ` and
`SatisfiesKaratzasDriftCondition`. -/
theorem exists_satisfiesHomogeneousBoundaryODE_of_karatzas {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) :
    ∃ φ η : ℝ → ℝ, SatisfiesHomogeneousBoundaryODE σ μ α φ η ∧
      (∀ x, 0 < φ x) ∧ (∀ x, deriv φ x < 0) ∧
      (∀ x, 0 < η x) ∧ (∀ x, 0 < deriv η x) ∧ (∀ x, 0 < wronskian φ η x) :=
  exists_satisfiesHomogeneousBoundaryODE hσ hα hμ.continuous
    (hK.linear_growth (hμ.differentiable one_ne_zero))

/-! ### 2. Exact Wronskian antiderivatives, Lemma 2.3, and sign counterexamples -/

/-- Constant-multiple scaling of `wronskian`. -/
theorem wronskian_const_mul (φ η : ℝ → ℝ) (c₁ c₂ s : ℝ) :
    wronskian (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) s = c₁ * c₂ * wronskian φ η s := by
  rw [wronskian_apply, wronskian_apply, deriv_const_mul_field, deriv_const_mul_field]; ring

private lemma wronskian_comp_neg {φ η : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (y : ℝ) :
    wronskian (fun z ↦ η (-z)) (fun z ↦ φ (-z)) y = wronskian φ η (-y) := by
  rw [wronskian_apply, wronskian_apply, deriv_comp_neg_apply hη y, deriv_comp_neg_apply hφ y]
  ring

/-- Positivity of `wronskian φ η` when $\varphi(0) > 0$ and $\eta(0) > 0$. -/
theorem wronskian_pos_of_pos {σ α : ℝ} {μ φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (s : ℝ) :
    0 < wronskian φ η s := by
  have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0 s
  have hη := hhom.eta_pos_and_deriv_pos hσ hα hη0 s
  rw [wronskian_apply]; nlinarith [hφ.1, hφ.2, hη.1, hη.2]

/-- Rescales $(\varphi, \eta)$ to be strictly positive at $0$. -/
theorem exists_pos_scale_signs {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hα : 0 < α) (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < c₁ * φ 0 ∧ 0 < c₂ * η 0 ∧
      SatisfiesHomogeneousBoundaryODE σ μ α (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) := by
  let c₁ : ℝ := if 0 < φ 0 then 1 else -1; let c₂ : ℝ := if 0 < η 0 then 1 else -1
  have hc₁ : c₁ ≠ 0 := by dsimp [c₁]; split_ifs <;> norm_num
  have hc₂ : c₂ ≠ 0 := by dsimp [c₂]; split_ifs <;> norm_num
  refine ⟨c₁, c₂, hc₁, hc₂, ?_, ?_, satisfiesHomogeneousBoundaryODE_scale hc₁ hc₂ hhom⟩
  · dsimp [c₁]; split_ifs with hp; · simpa using hp
    · linarith [lt_of_le_of_ne (not_lt.mp hp) (hhom.phi_ne_zero hα 0)]
  · dsimp [c₂]; split_ifs with hp; · simpa using hp
    · linarith [lt_of_le_of_ne (not_lt.mp hp) (hhom.eta_ne_zero hα 0)]

/-- Abel's Wronskian derivative identity specialized to `SatisfiesHomogeneousBoundaryODE`. -/
theorem SatisfiesHomogeneousBoundaryODE.hasDerivAt_wronskian {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    HasDerivAt (wronskian φ η) (-(2 * μ x / σ ^ 2) * wronskian φ η x) x :=
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp h
  hasDerivAt_wronskian_of_discountedGenerator_eq_zero hσ hiff.1 hiff.2.1 hiff.2.2.1 hiff.2.2.2.1 x

private lemma hasDerivAt_deriv_div_wronskian {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {u φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hu : ContDiff ℝ 2 u) (hu_ode : ∀ x, discountedGenerator σ μ α u x = 0)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (s : ℝ) :
    HasDerivAt (fun t ↦ deriv u t / wronskian φ η t)
      (2 * α * u s / (σ ^ 2 * wronskian φ η s)) s := by
  have hWs := (satisfiesHomogeneousBoundaryODE_iff.mp hhom).2.2.2.2.1 s
  have hdu := discountedGenerator_eq_zero_deriv2 hσ hu_ode s ▸
    (hu.differentiable_deriv_two s).hasDerivAt
  exact (hdu.div (hhom.hasDerivAt_wronskian hσ s) hWs).congr_deriv
    (by field_simp [pow_ne_zero 2 hσ.ne', hWs]; ring)

/-- Exact antiderivative
$\partial_s(\varphi' / W[\varphi, \eta]) = 2 \alpha \varphi / (\sigma^2 W)$. -/
theorem SatisfiesHomogeneousBoundaryODE.hasDerivAt_deriv_phi_div_wronskian {σ : ℝ} {μ : ℝ → ℝ}
    {α : ℝ} {φ η : ℝ → ℝ} (hσ : 0 < σ)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (s : ℝ) :
    HasDerivAt (fun t ↦ deriv φ t / wronskian φ η t)
      (2 * α * φ s / (σ ^ 2 * wronskian φ η s)) s :=
  hasDerivAt_deriv_div_wronskian hσ (satisfiesHomogeneousBoundaryODE_iff.mp h).1
    (satisfiesHomogeneousBoundaryODE_iff.mp h).2.2.1 h s

/-- Exact antiderivative $\partial_s(\eta' / W[\varphi, \eta]) = 2 \alpha \eta / (\sigma^2 W)$. -/
theorem SatisfiesHomogeneousBoundaryODE.hasDerivAt_deriv_eta_div_wronskian {σ : ℝ} {μ : ℝ → ℝ}
    {α : ℝ} {φ η : ℝ → ℝ} (hσ : 0 < σ)
    (h : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (s : ℝ) :
    HasDerivAt (fun t ↦ deriv η t / wronskian φ η t)
      (2 * α * η s / (σ ^ 2 * wronskian φ η s)) s :=
  hasDerivAt_deriv_div_wronskian hσ (satisfiesHomogeneousBoundaryODE_iff.mp h).2.1
    (satisfiesHomogeneousBoundaryODE_iff.mp h).2.2.2.1 h s

private lemma integrableOn_Iic_of_comp_neg {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun s ↦ f (-s)) (Ioi (-x))) : IntegrableOn f (Iic x) := by
  simpa [Function.comp_def, neg_Ici] using
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun s ↦ f (-s)) (s := Ici (-x))).mpr
      (hf.congr_set_ae Ioi_ae_eq_Ici.symm)

private lemma integrableOn_Ioi_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} (z : ℝ)
    (hgd : ∀ s, HasDerivAt g (g' s) s) (hg'_pos : ∀ s, 0 < g' s) (hg_le : ∀ s, g s ≤ 0) :
    IntegrableOn g' (Ioi z) ∧ ∫ s in Ioi z, g' s ≤ -g z := by
  have hg_mono : Monotone g :=
    (strictMono_of_deriv_pos fun s ↦ by rw [(hgd s).deriv]; exact hg'_pos s).monotone
  have ht_neg : Tendsto (fun s ↦ -g s) atTop (𝓝 (⨅ t : Ici (0 : ℝ), -g t)) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (fun _ _ _ _ hab ↦ neg_le_neg (hg_mono hab))
      ⟨0, by rintro _ ⟨t, -, rfl⟩; linarith [hg_le t]⟩
  have hL : 0 ≤ ⨅ t : Ici (0 : ℝ), -g t :=
    ge_of_tendsto ht_neg (Eventually.of_forall fun s ↦ by linarith [hg_le s])
  have ht : Tendsto g atTop (𝓝 (-(⨅ t : Ici (0 : ℝ), -g t))) := by simpa using ht_neg.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hgd s) (fun s _ ↦ (hg'_pos s).le) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hgd s) (fun s _ ↦ (hg'_pos s).le) ht]
  linarith

private lemma abs_setIntegral_mul_le {S : Set ℝ} {f g : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hg_nn : ∀ s, 0 ≤ g s) (hfg : IntegrableOn (fun s ↦ f s * g s) S) (hg : IntegrableOn g S) :
    |∫ s in S, f s * g s| ≤ M * ∫ s in S, g s := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hfg.norm (hg.const_mul M) ?_)
  intro s; change |f s * g s| ≤ M * g s; rw [abs_mul, abs_of_nonneg (hg_nn s)]
  exact mul_le_mul_of_nonneg_right (hM s) (hg_nn s)

/-- Upper resolvent kernel integrability and bound when $\varphi(0), \eta(0) > 0$. -/
theorem upper_kernel_integrable_and_le_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η)
    (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (x : ℝ) :
    IntegrableOn (fun s ↦ 2 * α * φ s / (σ ^ 2 * wronskian φ η s)) (Ioi x) ∧
      ∫ s in Ioi x, 2 * α * φ s / (σ ^ 2 * wronskian φ η s) ≤ -deriv φ x / wronskian φ η x := by
  have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0
  have hW := wronskian_pos_of_pos hσ hα hhom hφ0 hη0
  simpa [neg_div] using integrableOn_Ioi_of_hasDerivAt_nonpos x
    (hhom.hasDerivAt_deriv_phi_div_wronskian hσ)
    (fun s ↦ div_pos (mul_pos (by positivity) (hφ s).1) (mul_pos (sq_pos_of_pos hσ) (hW s)))
    fun s ↦ (div_neg_of_neg_of_pos (hφ s).2 (hW s)).le

/-- Lower resolvent kernel integrability and bound when $\varphi(0), \eta(0) > 0$. -/
theorem lower_kernel_integrable_and_le_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η)
    (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (x : ℝ) :
    IntegrableOn (fun s ↦ 2 * α * η s / (σ ^ 2 * wronskian φ η s)) (Iic x) ∧
      ∫ s in Iic x, 2 * α * η s / (σ ^ 2 * wronskian φ η s) ≤ deriv η x / wronskian φ η x := by
  obtain ⟨hint_r, hle_r⟩ := upper_kernel_integrable_and_le_of_pos hσ hα
    (satisfiesHomogeneousBoundaryODE_reflect hhom) (by simpa using hη0) (by simpa using hφ0) (-x)
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  simp only [wronskian_comp_neg (hiff.1.differentiable two_ne_zero)
    (hiff.2.1.differentiable two_ne_zero)] at hint_r hle_r
  rw [deriv_comp_neg_apply (hiff.2.1.differentiable two_ne_zero) (-x), neg_neg, neg_neg] at hle_r
  refine ⟨integrableOn_Iic_of_comp_neg hint_r, ?_⟩
  rwa [show (∫ s in Iic x, 2 * α * η s / (σ ^ 2 * wronskian φ η s)) =
      ∫ y in Ioi (-x), 2 * α * η (-y) / (σ ^ 2 * wronskian φ η (-y)) by
    rw [← integral_comp_neg_Iic x (fun y ↦ 2 * α * η (-y) / (σ ^ 2 * wronskian φ η (-y)))]
    simp only [neg_neg]]

/-- Integrability of the upper resolvent kernel on $(x, \infty)$ for any bounded continuous $h$.
-/
theorem integrableOn_resolventUpper_of_bounded {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (range h))
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    IntegrableOn (fun s ↦ (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s)) (Ioi x) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, hη0, hhom_s⟩ := exists_pos_scale_signs hα hhom
  obtain ⟨B, hB⟩ := abs_le_of_bounded hh_bdd
  have hprod : IntegrableOn (fun s ↦ (c₂ * (h s / α)) * (2 * α * (c₁ * φ s) /
      (σ ^ 2 * wronskian (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) s))) (Ioi x) :=
    (upper_kernel_integrable_and_le_of_pos hσ hα hhom_s hφ0 hη0 x).1.bdd_mul
      (continuous_const.mul (hh_cont.div_const α)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hα]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hB s) hα.le) (abs_nonneg c₂))
  refine hprod.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [wronskian_const_mul φ η c₁ c₂ s]
  field_simp [hc₁, hc₂, hα.ne', pow_ne_zero 2 hσ.ne',
    (satisfiesHomogeneousBoundaryODE_iff.mp hhom).2.2.2.2.1 s]

/-- Integrability of the lower resolvent kernel on $(-\infty, x]$ for any bounded continuous $h$.
-/
theorem integrableOn_resolventLower_of_bounded {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hh_cont : Continuous h) (hh_bdd : Bornology.IsBounded (range h))
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    IntegrableOn (fun s ↦ (2 * h s * η s) / (σ ^ 2 * wronskian φ η s)) (Iic x) := by
  obtain ⟨B, hB⟩ := abs_le_of_bounded hh_bdd
  have hint_r := integrableOn_resolventUpper_of_bounded hσ hα (hh_cont.comp continuous_neg)
    (isBounded_range_of_abs_le (fun y ↦ hB (-y)))
    (satisfiesHomogeneousBoundaryODE_reflect hhom) (-x)
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  simp only [wronskian_comp_neg (hiff.1.differentiable two_ne_zero)
    (hiff.2.1.differentiable two_ne_zero)] at hint_r
  exact integrableOn_Iic_of_comp_neg hint_r

/-- Integrability of `resolventIntegralUpper` kernel for any `IsAdmissibleRewardStructure`. -/
theorem SatisfiesHomogeneousBoundaryODE.integrableOn_resolventUpper {σ : ℝ} {μ : ℝ → ℝ}
    {α k K : ℝ} {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    IntegrableOn (fun s ↦ (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s)) (Ioi x) :=
  integrableOn_resolventUpper_of_bounded hσ hadm.1 hadm.continuous
    (isBounded_range_of_abs_le hadm.abs_le) hhom x

/-- Integrability of `resolventIntegralLower` kernel for any `IsAdmissibleRewardStructure`. -/
theorem SatisfiesHomogeneousBoundaryODE.integrableOn_resolventLower {σ : ℝ} {μ : ℝ → ℝ}
    {α k K : ℝ} {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    IntegrableOn (fun s ↦ (2 * h s * η s) / (σ ^ 2 * wronskian φ η s)) (Iic x) :=
  integrableOn_resolventLower_of_bounded hσ hadm.1 hadm.continuous
    (isBounded_range_of_abs_le hadm.abs_le) hhom x

/-- Continuity of `wronskian φ η` under `SatisfiesHomogeneousBoundaryODE`. -/
theorem continuous_wronskian_of_hom {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ η : ℝ → ℝ}
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) : Continuous (wronskian φ η) := by
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  rw [funext (wronskian_apply φ η)]
  exact (hiff.1.continuous.mul (hiff.2.1.continuous_deriv one_le_two)).sub
    ((hiff.1.continuous_deriv one_le_two).mul hiff.2.1.continuous)

/-- Derivative of `resolventIntegralLower` with respect to the upper limit. -/
theorem hasDerivAt_resolventIntegralLower {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    HasDerivAt (resolventIntegralLower σ h φ η)
      ((2 * h x * η x) / (σ ^ 2 * wronskian φ η x)) x := by
  let f : ℝ → ℝ := fun s ↦ (2 * h s * η s) / (σ ^ 2 * wronskian φ η s)
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hf_cont : Continuous f := ((continuous_const.mul hadm.continuous).mul hiff.2.1.continuous)
    |>.div (continuous_const.mul (continuous_wronskian_of_hom hhom))
    fun s ↦ mul_ne_zero (pow_ne_zero 2 hσ.ne') (hiff.2.2.2.2.1 s)
  rw [show resolventIntegralLower σ h φ η =
      fun y ↦ resolventIntegralLower σ h φ η 0 + ∫ s in (0 : ℝ)..y, f s by
    ext y; simp only [resolventIntegralLower_apply, f]
    linarith [intervalIntegral.integral_Iic_sub_Iic (hhom.integrableOn_resolventLower hσ hadm 0)
      (hhom.integrableOn_resolventLower hσ hadm y)]]
  exact (hf_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- Derivative of `resolventIntegralUpper` with respect to the lower limit. -/
theorem hasDerivAt_resolventIntegralUpper {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    HasDerivAt (resolventIntegralUpper σ h φ η)
      (-((2 * h x * φ x) / (σ ^ 2 * wronskian φ η x))) x := by
  let f : ℝ → ℝ := fun s ↦ (2 * h s * φ s) / (σ ^ 2 * wronskian φ η s)
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hf_cont : Continuous f := ((continuous_const.mul hadm.continuous).mul hiff.1.continuous)
    |>.div (continuous_const.mul (continuous_wronskian_of_hom hhom))
    fun s ↦ mul_ne_zero (pow_ne_zero 2 hσ.ne') (hiff.2.2.2.2.1 s)
  rw [show resolventIntegralUpper σ h φ η =
      fun y ↦ resolventIntegralUpper σ h φ η 0 - ∫ s in (0 : ℝ)..y, f s by
    ext y; simp only [resolventIntegralUpper_apply, f]
    linarith [intervalIntegral.integral_interval_add_Ioi
      (hhom.integrableOn_resolventUpper hσ hadm 0) (hhom.integrableOn_resolventUpper hσ hadm y)]]
  exact (hf_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub _

private lemma resolventIntegralLower_scale {σ : ℝ} (h φ η : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    resolventIntegralLower σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) x =
      c₁⁻¹ * resolventIntegralLower σ h φ η x := by
  simp only [resolventIntegralLower_apply, wronskian_const_mul]
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  by_cases hWs : wronskian φ η s = 0
  · rw [hWs]; simp
  · field_simp [hc₁, hc₂, hWs]

private lemma resolventIntegralUpper_scale {σ : ℝ} (h φ η : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    resolventIntegralUpper σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) x =
      c₂⁻¹ * resolventIntegralUpper σ h φ η x := by
  simp only [resolventIntegralUpper_apply, wronskian_const_mul]
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  by_cases hWs : wronskian φ η s = 0
  · rw [hWs]; simp
  · field_simp [hc₁, hc₂, hWs]

/-- Scaling invariance of `resolventSolution` under $(\varphi, \eta) \mapsto (c_1 \varphi,
c_2 \eta)$. -/
theorem resolventSolution_scale {σ : ℝ} (h φ η : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    resolventSolution σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) x =
      resolventSolution σ h φ η x := by
  simp only [resolventSolution_apply, resolventIntegralLower_scale h φ η hc₁ hc₂ x,
    resolventIntegralUpper_scale h φ η hc₁ hc₂ x]; field_simp [hc₁, hc₂]

private lemma resolventSolution_abs_le_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η)
    (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (x : ℝ) :
    |resolventSolution σ h φ η x| ≤ max |k| |K| := by
  have hα := hadm.1; have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0
  have hη := hhom.eta_pos_and_deriv_pos hσ hα hη0
  have hW := wronskian_pos_of_pos hσ hα hhom hφ0 hη0; let M := max |k| |K|
  have hh_le : ∀ s, |h s / α| ≤ M := fun s ↦ by
    rw [abs_div, abs_of_pos hα, div_le_iff₀ hα]; have hs := hadm.abs_le s
    rwa [abs_mul, abs_mul, abs_of_pos hα, ← mul_max_of_nonneg (|k|) (|K|) hα.le, mul_comm] at hs
  obtain ⟨hint_lo, hle_lo⟩ := lower_kernel_integrable_and_le_of_pos hσ hα hhom hφ0 hη0 x
  obtain ⟨hint_up, hle_up⟩ := upper_kernel_integrable_and_le_of_pos hσ hα hhom hφ0 hη0 x
  have hcongr : ∀ (u : ℝ → ℝ) (s : ℝ), (h s / α) * (2 * α * u s / (σ ^ 2 * wronskian φ η s)) =
      2 * h s * u s / (σ ^ 2 * wronskian φ η s) := fun u s ↦ by field_simp [hα.ne']
  have habs_lo := abs_setIntegral_mul_le hh_le (fun s ↦ by positivity [(hη s).1.le, (hW s).le])
    ((hhom.integrableOn_resolventLower hσ hadm x).congr_fun
      (fun s _ ↦ (hcongr η s).symm) measurableSet_Iic) hint_lo
  have habs_up := abs_setIntegral_mul_le hh_le (fun s ↦ by positivity [(hφ s).1.le, (hW s).le])
    ((hhom.integrableOn_resolventUpper hσ hadm x).congr_fun
      (fun s _ ↦ (hcongr φ s).symm) measurableSet_Ioi) hint_up
  simp_rw [hcongr] at habs_lo habs_up
  have hsum_le : φ x * (∫ s in Iic x, 2 * α * η s / (σ ^ 2 * wronskian φ η s)) +
      η x * (∫ s in Ioi x, 2 * α * φ s / (σ ^ 2 * wronskian φ η s)) ≤ 1 := by
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hle_lo (hφ x).1.le)
      (mul_le_mul_of_nonneg_left hle_up (hη x).1.le)
    have h2 : φ x * (deriv η x / wronskian φ η x) + η x * (-deriv φ x / wronskian φ η x) = 1 := by
      rw [wronskian_apply]; field_simp [show φ x * deriv η x - deriv φ x * η x ≠ 0 from
        by simpa [wronskian_apply] using (hW x).ne']; ring
    linarith
  rw [resolventSolution_apply, resolventIntegralLower_apply, resolventIntegralUpper_apply]
  have hlo := mul_le_mul_of_nonneg_left habs_lo (hφ x).1.le
  have hup := mul_le_mul_of_nonneg_left habs_up (hη x).1.le
  rw [← abs_of_pos (hφ x).1, ← abs_mul] at hlo; rw [← abs_of_pos (hη x).1, ← abs_mul] at hup
  have h1 := (abs_add_le _ _).trans (add_le_add hlo hup)
  rw [abs_of_pos (hφ x).1, abs_of_pos (hη x).1] at h1
  calc _ ≤ M * (φ x * (∫ s in Iic x, 2 * α * η s / (σ ^ 2 * wronskian φ η s)) +
            η x * (∫ s in Ioi x, 2 * α * φ s / (σ ^ 2 * wronskian φ η s))) := by linarith
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hsum_le ((abs_nonneg k).trans (le_max_left _ _))
    _ = M := mul_one _

/-- **Lemma 2.3** (repaired sign convention matching Karatzas 1984, Eq. (3.5)):
`resolventSolution` is $C^2$, globally bounded by $\max(|k|, |K|)$, and solves
$\mathcal{L}_\alpha[p_\alpha] = -h$. -/
theorem resolventSolution_isBounded_and_solves {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    ContDiff ℝ 2 (resolventSolution σ h φ η) ∧
      (∀ x, deriv (resolventSolution σ h φ η) x =
        deriv φ x * resolventIntegralLower σ h φ η x +
          deriv η x * resolventIntegralUpper σ h φ η x) ∧
      (∀ x, discountedGenerator σ μ α (resolventSolution σ h φ η) x = -h x) ∧
      (∀ x, |resolventSolution σ h φ η x| ≤ max |k| |K|) := by
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hd1 : ∀ x, HasDerivAt (resolventSolution σ h φ η)
      (deriv φ x * resolventIntegralLower σ h φ η x +
        deriv η x * resolventIntegralUpper σ h φ η x) x := fun x ↦ by
    rw [resolventSolution_def]
    exact (((hiff.1.differentiable two_ne_zero x).hasDerivAt.mul
      (hasDerivAt_resolventIntegralLower hσ hadm hhom x)).add
      ((hiff.2.1.differentiable two_ne_zero x).hasDerivAt.mul
        (hasDerivAt_resolventIntegralUpper hσ hadm hhom x))).congr_deriv (by ring)
  have hd2 : ∀ x, HasDerivAt (fun y ↦ deriv φ y * resolventIntegralLower σ h φ η y +
        deriv η y * resolventIntegralUpper σ h φ η y)
      (deriv (deriv φ) x * resolventIntegralLower σ h φ η x +
        deriv (deriv η) x * resolventIntegralUpper σ h φ η x - 2 * h x / σ ^ 2) x := fun x ↦ by
    have hWs := hiff.2.2.2.2.1 x
    refine (((hiff.1.differentiable_deriv_two x).hasDerivAt.mul
      (hasDerivAt_resolventIntegralLower hσ hadm hhom x)).add
      ((hiff.2.1.differentiable_deriv_two x).hasDerivAt.mul
        (hasDerivAt_resolventIntegralUpper hσ hadm hhom x))).congr_deriv ?_
    have hW := wronskian_apply φ η x; field_simp [hσ2, hWs]; rw [hW]; ring
  have hd2_cont : Continuous fun x ↦ deriv (deriv φ) x * resolventIntegralLower σ h φ η x +
      deriv (deriv η) x * resolventIntegralUpper σ h φ η x - 2 * h x / σ ^ 2 := by
    have hcdφ2 : Continuous (deriv (deriv φ)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hiff.1)).2.2.continuous_deriv
        le_rfl
    have hcdη2 : Continuous (deriv (deriv η)) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) η from hiff.2.1)).2.2.continuous_deriv
        le_rfl
    exact ((hcdφ2.mul (Differentiable.continuous fun x ↦
        (hasDerivAt_resolventIntegralLower hσ hadm hhom x).differentiableAt)).add
      (hcdη2.mul (Differentiable.continuous fun x ↦
        (hasDerivAt_resolventIntegralUpper hσ hadm hhom x).differentiableAt))).sub
      ((continuous_const.mul hadm.continuous).div_const _)
  refine ⟨contDiff2_of_deriv2 hd1 hd2 hd2_cont, fun x ↦ (hd1 x).deriv, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [discountedGenerator_apply, show deriv (resolventSolution σ h φ η) = fun y ↦
        deriv φ y * resolventIntegralLower σ h φ η y +
          deriv η y * resolventIntegralUpper σ h φ η y from funext fun y ↦ (hd1 y).deriv,
      (hd2 x).deriv, resolventSolution_apply]
    have hφx := hiff.2.2.1 x; have hηx := hiff.2.2.2.1 x; rw [discountedGenerator_apply] at hφx hηx
    have h1 : (σ ^ 2 / 2) * (2 * h x / σ ^ 2) = h x := by field_simp [hσ2]
    linarith [congrArg (· * resolventIntegralLower σ h φ η x) hφx,
      congrArg (· * resolventIntegralUpper σ h φ η x) hηx]
  · obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, hη0, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
    rw [← resolventSolution_scale h φ η hc₁ hc₂ x]
    exact resolventSolution_abs_le_of_pos hσ hadm hhom_s hφ0 hη0 x

/-- Uniqueness of `resolventSolution` (solving $\mathcal{L}_\alpha[p] = -h$) and
`-resolventSolution` (solving $\mathcal{L}_\alpha[q] = h$) among bounded $C^2$ functions. -/
theorem resolventSolution_unique_of_bounded {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : Continuous μ) (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    (∀ p : ℝ → ℝ, ContDiff ℝ 2 p → Bornology.IsBounded (range p) →
        (∀ x, discountedGenerator σ μ α p x = -h x) → p = resolventSolution σ h φ η) ∧
      (∀ q : ℝ → ℝ, ContDiff ℝ 2 q → Bornology.IsBounded (range q) →
        (∀ x, discountedGenerator σ μ α q x = h x) → q = -resolventSolution σ h φ η) := by
  obtain ⟨hp_cd, -, hp_gen, hp_bdd⟩ := resolventSolution_isBounded_and_solves hσ hadm hhom
  have huniq : ∀ p : ℝ → ℝ, ContDiff ℝ 2 p → Bornology.IsBounded (range p) →
      (∀ x, discountedGenerator σ μ α p x = -h x) → p = resolventSolution σ h φ η := by
    intro p hcd hbdd hgen; obtain ⟨B₁, hB₁⟩ := abs_le_of_bounded hbdd
    have hzero := eq_zero_of_bounded_of_discountedGenerator_eq_zero hσ hadm.1 hμ hlin
      (hcd.sub hp_cd) (isBounded_range_of_abs_le (B := B₁ + max |k| |K|) fun x ↦
        (abs_sub _ _).trans (add_le_add (hB₁ x) (hp_bdd x))) fun x ↦ by
        change discountedGenerator σ μ α (p - resolventSolution σ h φ η) x = 0
        rw [discountedGenerator_sub hcd hp_cd x, hgen x, hp_gen x]; ring
    ext x; exact sub_eq_zero.mp (hzero x)
  refine ⟨huniq, fun q hcd hbdd hgen ↦ ?_⟩
  obtain ⟨B, hB⟩ := abs_le_of_bounded hbdd
  have hq' := huniq (-q) hcd.neg (isBounded_range_of_abs_le fun x ↦ by
    rw [Pi.neg_apply, abs_neg]; exact hB x) fun x ↦ by rw [discountedGenerator_neg, hgen x]
  ext x; have hx := congrFun hq' x; simp only [Pi.neg_apply] at hx; rw [Pi.neg_apply]; linarith

/-! ### 3. Wronskian-integral equivalence and Example 2.4 -/

/-- Karatzas Wronskian representation equals `gittinsAnalyticFormula` on `resolventSolution`
(`BAND_MR.tex:445, 472`). -/
theorem gittinsWronskianFormula_resolventSolution_eq {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    (deriv (resolventSolution σ h φ η) x * φ x -
        deriv φ x * resolventSolution σ h φ η x) / (-deriv φ x) =
      gittinsWronskianFormula (resolventSolution σ h φ η) φ x ∧
    gittinsWronskianFormula (resolventSolution σ h φ η) φ x =
      gittinsAnalyticFormula σ h φ η x := by
  have hd_ne := hhom.deriv_phi_ne_zero hσ hadm.1 x
  have h1 : (deriv (resolventSolution σ h φ η) x * φ x -
      deriv φ x * resolventSolution σ h φ η x) / (-deriv φ x) =
      gittinsWronskianFormula (resolventSolution σ h φ η) φ x := by
    rw [gittinsWronskianFormula_apply, wronskian_one_left, wronskian_apply]; field_simp [hd_ne]
    ring
  refine ⟨h1, ?_⟩
  rw [← h1, gittinsAnalyticFormula_apply, wronskian_one_right,
    (resolventSolution_isBounded_and_solves hσ hadm hhom).2.1 x, resolventSolution_apply,
    wronskian_apply]
  field_simp [hd_ne]; ring

/-- Scale invariance of `gittinsAnalyticFormula` under $(\varphi, \eta) \mapsto
(c_1 \varphi, c_2 \eta)$. -/
theorem gittinsAnalyticFormula_scale {σ : ℝ} (h φ η : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (x : ℝ) :
    gittinsAnalyticFormula σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) x =
      gittinsAnalyticFormula σ h φ η x := by
  simp only [gittinsAnalyticFormula_apply, wronskian_one_right, wronskian_const_mul,
    deriv_const_mul_field, resolventIntegralUpper_scale h φ η hc₁ hc₂ x]
  by_cases hdφ : deriv φ x = 0 <;> [simp [hdφ]; field_simp [hc₁, hc₂, hdφ]]

/-- **Example 2.4** (`BAND_MR.tex:558-564`): exponential fundamental solutions for driftless
Brownian motion satisfy `SatisfiesHomogeneousBoundaryODE` with constant Wronskian. -/
theorem bm_satisfiesHomogeneousBoundaryODE {σ₁ α : ℝ} (hσ₁ : 0 < σ₁) (hα : 0 < α) :
    let r : ℝ := Real.sqrt (2 * α) / σ₁
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-r * x)
    let η : ℝ → ℝ := fun x ↦ Real.exp (r * x)
    SatisfiesHomogeneousBoundaryODE σ₁ 0 α φ η ∧
      (∀ x, wronskian φ η x = 2 * r) ∧
      (∀ x, wronskian φ (fun _ ↦ 1) x = r * Real.exp (-r * x)) := by
  dsimp only; set r : ℝ := Real.sqrt (2 * α) / σ₁
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ₁
  have hr_sq : r ^ 2 = 2 * α / σ₁ ^ 2 := by dsimp [r]; rw [div_pow, Real.sq_sqrt (by positivity)]
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-r * x); let η : ℝ → ℝ := fun x ↦ Real.exp (r * x)
  have hd : ∀ (c : ℝ) x, HasDerivAt (fun y ↦ Real.exp (c * y)) (c * Real.exp (c * x)) x :=
    fun c x ↦ by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  have hW : ∀ x, wronskian φ η x = 2 * r := fun x ↦ by
    rw [wronskian_apply, (hd (-r) x).deriv, (hd r x).deriv]
    have hexp : φ x * η x = 1 := by
      dsimp [φ, η]; rw [← Real.exp_add, show -r * x + r * x = 0 by ring, Real.exp_zero]
    rw [show φ x * (r * η x) - -r * φ x * η x = 2 * r * (φ x * η x) by ring, hexp, mul_one]
  have hgen : ∀ (c : ℝ), c ^ 2 = 2 * α / σ₁ ^ 2 →
      ∀ x, discountedGenerator σ₁ 0 α (fun y ↦ Real.exp (c * y)) x = 0 := fun c hc2 x ↦ by
    have hd2 : deriv (deriv fun y ↦ Real.exp (c * y)) x = c ^ 2 * Real.exp (c * x) := by
      rw [show deriv (fun y ↦ Real.exp (c * y)) = fun y ↦ c * Real.exp (c * y) from
        funext fun y ↦ (hd c y).deriv, deriv_const_mul_field, (hd c x).deriv]; ring
    rw [discountedGenerator_apply, show (0 : ℝ → ℝ) x = 0 from rfl, zero_mul, add_zero, hd2, hc2]
    field_simp [pow_ne_zero 2 hσ₁.ne']; ring
  refine ⟨satisfiesHomogeneousBoundaryODE_iff.mpr
    ⟨(contDiff_const.mul contDiff_id).exp, (contDiff_const.mul contDiff_id).exp,
      hgen (-r) (by rw [neg_sq]; exact hr_sq), hgen r hr_sq, fun x ↦ by rw [hW x]; positivity,
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hr_pos)).congr fun x ↦ by simp [neg_mul]),
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr_pos)⟩,
    hW, fun x ↦ by rw [wronskian_one_right, (hd (-r) x).deriv]; ring⟩

/-- **Example 2.4** (`BAND_MR.tex:568-572`): closed-form Brownian motion Gittins index
equivalence between `gittinsAnalyticFormula` and `bmGittinsFormula`. -/
theorem gittinsAnalyticFormula_bm_eq {σ₁ α k K : ℝ} {h : ℝ → ℝ} (hσ₁ : 0 < σ₁)
    (hadm : IsAdmissibleRewardStructure h α k K) (x : ℝ) :
    let r : ℝ := Real.sqrt (2 * α) / σ₁
    let φ : ℝ → ℝ := fun y ↦ Real.exp (-r * y)
    let η : ℝ → ℝ := fun y ↦ Real.exp (r * y)
    gittinsAnalyticFormula σ₁ h φ η x =
        (σ₁ / Real.sqrt (2 * α)) *
          ∫ s in Ioi x, (2 * h s / σ₁ ^ 2) * Real.exp (-r * (s - x)) ∧
      gittinsAnalyticFormula σ₁ h φ η x = bmGittinsFormula σ₁ α h x := by
  dsimp only; have hα := hadm.1; set r : ℝ := Real.sqrt (2 * α) / σ₁
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ₁
  have hinv : r⁻¹ = σ₁ / Real.sqrt (2 * α) := by dsimp [r]; rw [inv_div]
  let φ : ℝ → ℝ := fun y ↦ Real.exp (-r * y); let η : ℝ → ℝ := fun y ↦ Real.exp (r * y)
  obtain ⟨hhom, hW, hW1⟩ := bm_satisfiesHomogeneousBoundaryODE hσ₁ hα
  have hmid : gittinsAnalyticFormula σ₁ h φ η x =
      (σ₁ / Real.sqrt (2 * α)) * ∫ s in Ioi x, (2 * h s / σ₁ ^ 2) * Real.exp (-r * (s - x)) := by
    rw [gittinsAnalyticFormula_apply, hW x, hW1 x, resolventIntegralUpper_apply]
    have hker : (fun s ↦ 2 * h s * φ s / (σ₁ ^ 2 * wronskian φ η s)) = fun s ↦
        (2 * r)⁻¹ * (Real.exp (-r * x) * ((2 * h s / σ₁ ^ 2) * Real.exp (-r * (s - x)))) := by
      ext s; rw [hW s]; dsimp only [φ]
      rw [show -r * s = -r * x + -r * (s - x) by ring, Real.exp_add,
        show Real.sqrt (2 * α) = r * σ₁ by dsimp [r]; field_simp [hσ₁.ne']]
      field_simp [hr_pos.ne', hσ₁.ne']
    rw [hker, integral_const_mul, integral_const_mul, ← hinv,
      show Real.sqrt (2 * α) / σ₁ = r from rfl]
    field_simp [hr_pos.ne', (Real.exp_pos (-r * x)).ne']
  refine ⟨hmid, ?_⟩; rw [hmid, bmGittinsFormula_apply]
  let f : ℝ → ℝ := fun z ↦ x + σ₁ * z / Real.sqrt (2 * α)
  let g : ℝ → ℝ := fun s ↦ (2 * h s / σ₁ ^ 2) * Real.exp (-r * (s - x))
  have hf_cont : Continuous f :=
    continuous_const.add ((continuous_const.mul continuous_id).div_const _)
  have harg : ∀ z, -r * (f z - x) = -z := fun z ↦ by
    dsimp [f, r]; field_simp [hσ₁.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * α)).ne']; ring
  have hbdd_c : ∀ C : ℝ, 0 < C → ∀ s, ‖(2 * h s / σ₁ ^ 2) * C‖ ≤
      (2 * max |α * k| |α * K| / σ₁ ^ 2) * C := fun C hC s ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (sq_pos_of_pos hσ₁), abs_of_pos hC]; gcongr; exact hadm.abs_le s
  have hint_g : IntegrableOn g (Ioi x) := IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr_pos) x).bdd_mul
      (((continuous_const.mul hadm.continuous).div_const (σ₁ ^ 2)).mul
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall (hbdd_c (Real.exp (r * x)) (Real.exp_pos _))))
    (fun s _ ↦ by dsimp [g]; rw [show -r * (s - x) = r * x + -r * s by ring, Real.exp_add]; ring)
    measurableSet_Ioi
  have hint_comp : IntegrableOn (fun z ↦ (g ∘ f) z * r⁻¹) (Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi (0 : ℝ)).bdd_mul
      (((continuous_const.mul (hadm.continuous.comp hf_cont)).div_const (σ₁ ^ 2)).mul
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hbdd_c r⁻¹ (inv_pos.mpr hr_pos) (f z)))
      (fun z _ ↦ by dsimp [g, Function.comp_def]; rw [harg z]; ring) measurableSet_Ioi
  have hcov := integral_comp_mul_deriv_Ioi hf_cont.continuousOn
    (tendsto_atTop_add_const_left atTop x
      ((tendsto_id.const_mul_atTop hσ₁).atTop_div_const (Real.sqrt_pos.mpr (by positivity))))
    (fun z _ ↦ ((((hasDerivAt_id z).const_mul σ₁).div_const (Real.sqrt (2 * α))
      |>.const_add x).congr_deriv (by rw [hinv]; ring)).hasDerivWithinAt)
    (((continuous_const.mul hadm.continuous).div_const _).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    ((hint_g.congr_set_ae Ioi_ae_eq_Ici.symm).mono_set fun _ ⟨z, hz, hy⟩ ↦ by
      rw [← hy]; exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg hσ₁.le (mem_Ici.mp hz)) (Real.sqrt_nonneg _))) hint_comp
  change ∫ z in Ioi (0 : ℝ), g (f z) * r⁻¹ = ∫ s in Ioi (f 0), g s at hcov
  rw [show f 0 = x by simp [f], integral_mul_const] at hcov
  rw [← hcov, show (fun z ↦ g (f z)) =
      fun z ↦ (2 / σ₁ ^ 2) * (h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z)) from
    funext fun z ↦ by dsimp [g]; rw [harg z]; dsimp [f]; ring, integral_const_mul, hinv]
  have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  rw [show (σ₁ / Real.sqrt (2 * α)) * (((2 / σ₁ ^ 2) *
        ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z)) *
        (σ₁ / Real.sqrt (2 * α))) =
      ((2 * σ₁ ^ 2) / (σ₁ ^ 2 * Real.sqrt (2 * α) ^ 2)) *
        ∫ z in Ioi (0 : ℝ), h (x + σ₁ * z / Real.sqrt (2 * α)) * Real.exp (-z) by ring, hsq]
  field_simp [hσ₁.ne', hα.ne']


end Papers.arxiv_2311_13461
