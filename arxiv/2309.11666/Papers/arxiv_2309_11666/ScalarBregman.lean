module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Set.Function
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Scalar Bregman Generators, Concavity Index, and Convexity Estimates on $[0, 1]$

This module develops the one-dimensional real-analytic theory of Bregman generators $U$ on $[0, 1]$
and their scalar Bregman divergences $d_U : [0, 1] \times [0, 1] \to [0, \infty]$, formalized in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_11666.unitDeriv`, `IsBregmanGen`: boundary-safe derivative within $(0, 1]$
  and continuous, strictly convex generators $U \in C([0, 1]) \cap C^1((0, 1])$.
* `unitDerivZero`, `tendsto_unitDeriv_nhdsGT_zero`, `tendsto_mul_unitDeriv_nhdsGT_zero`: limit
  $U'(0) \in [-\infty, \infty)$ and vanishing boundary product $\lim_{h \downarrow 0} h U'(h) = 0$.
* `scalarBregmanReal`, `scalarBregman`: scalar Bregman divergence $d_U(r, r_0)$ on $[0, 1] \times
  (0, 1]$ and its continuous $[0, \infty]$ extension to $[0, 1] \times [0, 1]$.
* `IsRegularBregmanGen`, `derivInv`, `radiusParamScalar`, `curvatureBoundScalar`: regular
  generators ($U'' > 0$, $U'(0) = -\infty$, $r U''(r)$ non-decreasing), inverse derivative $e_U$,
  radius parameter $R_U(D) \in [1/2, 1)$, and curvature bound $\nu_U(R)$.
* `concavityIndex`, `concavityIndexSup`, `concavityIndexSup_le_one_iff_monotoneOn`,
  `concavityIndexSup_eq_one_iff_monotoneOn`, `exists_derivInv_le_exp`: concavity index $q_U, Q_U$,
  sharp monotonicity characterization of $r U''(r)$, and exponential bound on $e_U$.
* `affineGen`, `gen_convex_comb_ge`, `scalarBregmanReal_convex_comb_ge`,
  `strictMonoOn_linear_sub_symm_gen`, `neg_symm_gen_le_curvatureBoundScalar`: affine scaling and
  four-term / symmetric-penalty inequalities for the transport error bound.

## Source correspondence

* Section 1, Definition 1.1 (`main.tex` lines 145–161) and Section 2 (`main.tex` lines 364–400):
  `IsBregmanGen`, `scalarBregmanReal`, `scalarBregman`, positivity and strict convexity.
* Section 2, Lemma 2.1 (`main.tex` lines 374–380) and Appendix A (`main.tex` lines 1788–1829):
  `unitDerivZero`, `tendsto_unitDeriv_nhdsGT_zero`, `tendsto_mul_unitDeriv_nhdsGT_zero`.
* Section 1, Assumption 1.3 (`main.tex` lines 193–197), Definition 1.6 (`main.tex` lines 230–244),
  Subsection 2.2 (`main.tex` lines 425–445): `IsRegularBregmanGen`, `derivInv`,
  `existsUnique_radiusParamScalar`, `radiusParamScalar`, `curvatureBoundScalar`,
  `curvatureBoundScalar_le`, `unitDeriv_one_le_curvatureBoundScalar`.
* Subsection 2.3 (`main.tex` lines 471–539): `concavityIndex`, `concavityIndexSup`,
  `concavityIndex_of_contDiffOn_three`, `concavityIndexSup_le_one_iff_monotoneOn`,
  `one_le_concavityIndexSup`, `concavityIndexSup_eq_one_iff_monotoneOn`, `exists_derivInv_le_exp`.
* Section 3, Lemma 3.1 (`main.tex` lines 595–626): `affineGen` and invariance.
* Section 3, Lemma 3.2 (`main.tex` lines 637–646) and Appendix C (`main.tex` lines 1848–1990):
  `gen_convex_comb_ge` and `scalarBregmanReal_convex_comb_ge`.
* Section 3, Lemma 3.3 (`main.tex` lines 652–666) and Appendix D (`main.tex` lines 1992–2027):
  `strictMonoOn_linear_sub_symm_gen`, `neg_symm_gen_le_curvatureBoundScalar`.

## Formalization notes

* Subsection 2.3 (`arXiv:2309.11666`, `main.tex` lines 511–514) states that for $U \in C^2((0, 1))$
  with $U'' > 0$, $Q_U = 1$ is equivalent to $r \mapsto r U''(r)$ non-decreasing on $(0, 1)$.
  Without $\lim_{h \downarrow 0} U'(h) = -\infty$ from the preceding sentence, $U(r) = r^2$
  satisfies $U \in C^2((0, 1))$, $U''(r) = 2 > 0$, and $r \mapsto 2r$ non-decreasing, whereas
  $q_U(r) = 0$ and $Q_U = 0 \ne 1$ (`concavityIndexSup_sq_eq_zero`). For general
  $U \in C^2((0, 1))$ with $U'' > 0$, monotonicity of $r U''(r)$ is equivalent to $Q_U \le 1$
  (`concavityIndexSup_le_one_iff_monotoneOn`), and adding $\lim_{h \downarrow 0} U'(h) = -\infty$
  gives $1 \le Q_U$ (`one_le_concavityIndexSup`) and $Q_U = 1$
  (`concavityIndexSup_eq_one_iff_monotoneOn`).
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Boundary-Safe Derivative and Bregman Generators on $[0, 1]$ -/

/-- Derivative of $U : \mathbb{R} \to \mathbb{R}$ within $(0, 1]$, agreeing with the ordinary
derivative on $(0, 1)$ and the left-hand derivative at $r = 1$. -/
@[expose] noncomputable def unitDeriv (U : ℝ → ℝ) (r : ℝ) : ℝ := derivWithin U (Ioc 0 1) r

/-- Unfolding equation for `unitDeriv`. -/
theorem unitDeriv_def (U : ℝ → ℝ) (r : ℝ) : unitDeriv U r = derivWithin U (Ioc 0 1) r := rfl

/-- On $(0, 1)$, `unitDeriv` agrees with the ordinary derivative `deriv`. -/
theorem unitDeriv_eq_deriv_of_mem_Ioo {U : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo 0 1) :
    unitDeriv U r = deriv U r :=
  derivWithin_of_mem_nhds (mem_nhds_iff.mpr ⟨Ioo 0 1, Ioo_subset_Ioc_self, isOpen_Ioo, hr⟩)

/-- At $r = 1$, if $U$ is differentiable at $1$, then `unitDeriv U 1 = deriv U 1`. -/
theorem unitDeriv_one_eq_deriv {U : ℝ → ℝ} (h : DifferentiableAt ℝ U 1) :
    unitDeriv U 1 = deriv U 1 := h.derivWithin (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)

/-- A scalar Bregman generator on $[0, 1]$: continuous and strictly convex on $[0, 1]$, and
continuously differentiable on $(0, 1]$. -/
@[expose] def IsBregmanGen (U : ℝ → ℝ) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ StrictConvexOn ℝ (Icc 0 1) U ∧ ContDiffOn ℝ 1 U (Ioc 0 1)

/-- Definitional equality for `IsBregmanGen`. -/
theorem isBregmanGen_def (U : ℝ → ℝ) :
    IsBregmanGen U =
      (ContinuousOn U (Icc 0 1) ∧ StrictConvexOn ℝ (Icc 0 1) U ∧ ContDiffOn ℝ 1 U (Ioc 0 1)) := rfl

/-- Logical characterization of `IsBregmanGen`. -/
@[simp, grind =]
theorem isBregmanGen_iff {U : ℝ → ℝ} :
    IsBregmanGen U ↔
      ContinuousOn U (Icc 0 1) ∧ StrictConvexOn ℝ (Icc 0 1) U ∧ ContDiffOn ℝ 1 U (Ioc 0 1) :=
  Iff.rfl

/-- A Bregman generator is differentiable within $(0, 1]$ at every point of $(0, 1]$. -/
theorem IsBregmanGen.differentiableWithinAt {U : ℝ → ℝ} (hU : IsBregmanGen U) {r : ℝ}
    (hr : r ∈ Ioc 0 1) : DifferentiableWithinAt ℝ U (Ioc 0 1) r :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp hU.2.2).1 r hr

/-- A Bregman generator is differentiable at every interior point $r \in (0, 1)$. -/
theorem IsBregmanGen.differentiableAt_of_mem_Ioo {U : ℝ → ℝ} (hU : IsBregmanGen U) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : DifferentiableAt ℝ U r :=
  (hU.differentiableWithinAt ⟨hr.1, hr.2.le⟩).differentiableAt
    (mem_nhds_iff.mpr ⟨Ioo 0 1, Ioo_subset_Ioc_self, isOpen_Ioo, hr⟩)

/-- For a Bregman generator $U$, `unitDeriv U` is continuous on $(0, 1]$. -/
theorem IsBregmanGen.continuousOn_unitDeriv {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    ContinuousOn (unitDeriv U) (Ioc 0 1) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp hU.2.2).2

/-- For a Bregman generator $U$, `unitDeriv U` is strictly increasing on $(0, 1]$. -/
theorem IsBregmanGen.strictMonoOn_unitDeriv {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    StrictMonoOn (unitDeriv U) (Ioc 0 1) :=
  (hU.2.1.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).strictMonoOn_derivWithin
    fun _ hr ↦ hU.differentiableWithinAt hr

private lemma eventuallyEq_Icc_Ioc_of_pos {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (Icc 0 1 : Set ℝ) =ᶠ[𝓝 r₀] Ioc 0 1 := by
  filter_upwards [Ioi_mem_nhds hr₀] with x hx
  exact ⟨fun h ↦ ⟨hx, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩

/-- Continuity from the right at $0$ for a Bregman generator:
$U(h) \to U(0)$ as $h \downarrow 0$. -/
theorem IsBregmanGen.tendsto_nhdsGT_zero {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
  (hU.1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)

/-- Strict tangent lower bound $(r - r_0) U'(r_0) < U(r) - U(r_0)$ for $r \in [0, 1]$,
$r_0 \in (0, 1]$, and $r \ne r_0$. -/
theorem IsBregmanGen.sub_lt_mul_unitDeriv {U : ℝ → ℝ} (hU : IsBregmanGen U) {r r₀ : ℝ}
    (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) (hne : r ≠ r₀) :
    (r - r₀) * unitDeriv U r₀ < U r - U r₀ := by
  have hdiff := (differentiableWithinAt_congr_set (eventuallyEq_Icc_Ioc_of_pos hr₀.1)).mpr
    (hU.differentiableWithinAt hr₀)
  have hd_eq : derivWithin U (Icc 0 1) r₀ = unitDeriv U r₀ :=
    derivWithin_congr_set (eventuallyEq_Icc_Ioc_of_pos hr₀.1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hU.2.1.slope_lt_derivWithin hr (Ioc_subset_Icc_self hr₀) hlt hdiff
    rw [slope_def_field, hd_eq, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hU.2.1.derivWithin_lt_slope (Ioc_subset_Icc_self hr₀) hr hgt hdiff
    rw [slope_def_field, hd_eq, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private lemma strictConvexOn_linear_comb {U : ℝ → ℝ} (hU : StrictConvexOn ℝ (Icc 0 1) U)
    {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    StrictConvexOn ℝ (Icc 0 1) (fun r ↦ a * U r + b * r + c) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hne p q hp hq hpq ↦ ?_⟩
  have hstrict := hU.2 hx hy hne hp hq hpq; simp only [smul_eq_mul] at hstrict ⊢
  have hmul := mul_lt_mul_of_pos_left hstrict ha
  have hlin : b * (p * x + q * y) + c = p * (b * x + c) + q * (b * y + c) := by
    calc b * (p * x + q * y) + c = b * (p * x + q * y) + (p + q) * c := by rw [hpq, one_mul]
      _ = p * (b * x + c) + q * (b * y + c) := by ring
  linarith

/-! ### 2. Limiting Behavior at $0$ -/

/-- Extended-real right-hand limit $U'(0) := \inf_{h \in (0, 1]} U'(h) \in [-\infty, \infty)$. -/
@[expose] noncomputable def unitDerivZero (U : ℝ → ℝ) : EReal :=
  sInf ((fun h ↦ (unitDeriv U h : EReal)) '' Ioc 0 1)

/-- Unfolding equation for `unitDerivZero`. -/
theorem unitDerivZero_def (U : ℝ → ℝ) :
    unitDerivZero U = sInf ((fun h ↦ (unitDeriv U h : EReal)) '' Ioc 0 1) := rfl

/-- The infimum `unitDerivZero U` is strictly less than $\infty$. -/
theorem unitDerivZero_lt_top (U : ℝ → ℝ) : unitDerivZero U < ⊤ :=
  lt_of_le_of_lt (sInf_le (mem_image_of_mem _ ⟨zero_lt_one, le_rfl⟩))
    (EReal.coe_lt_top (unitDeriv U 1))

/-- As $h \downarrow 0$, $(U'(h) : \overline{\mathbb{R}})$ converges to `unitDerivZero U`. -/
theorem tendsto_unitDeriv_nhdsGT_zero {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    Tendsto (fun h ↦ (unitDeriv U h : EReal)) (𝓝[>] 0) (𝓝 (unitDerivZero U)) := by
  have hmono := hU.strictMonoOn_unitDeriv.monotoneOn
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact ha.trans_le (sInf_le (mem_image_of_mem _ hh))
  · obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hh₀a⟩ := sInf_lt_iff.mp ha
    filter_upwards [Ioo_mem_nhdsGT hh₀.1] with h hh
    exact (EReal.coe_le_coe_iff.mpr (hmono ⟨hh.1, hh.2.le.trans hh₀.2⟩ hh₀ hh.2.le)).trans_lt hh₀a

/-- For a Bregman generator $U$, `unitDerivZero U = ⊥` holds iff $U'(h) \to -\infty$ as
$h \downarrow 0$. -/
theorem unitDerivZero_eq_bot_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    unitDerivZero U = ⊥ ↔ Tendsto (unitDeriv U) (𝓝[>] 0) atBot := by
  refine ⟨fun hbot ↦ tendsto_atBot.mpr fun b ↦ ?_, fun hbot ↦ ?_⟩
  · filter_upwards [(hbot ▸ tendsto_unitDeriv_nhdsGT_zero hU).eventually
      (Iio_mem_nhds (EReal.bot_lt_coe b))] with h hh
    exact (EReal.coe_lt_coe_iff.mp hh).le
  · generalize hval : unitDerivZero U = z
    induction z with
    | bot => rfl | top => exact absurd hval (unitDerivZero_lt_top U).ne
    | coe x =>
      obtain ⟨h, _, hh⟩ := ((hbot.eventually (eventually_le_atBot (x - 1))).and
        (Ioc_mem_nhdsGT zero_lt_one)).exists
      have h1 : unitDerivZero U ≤ (unitDeriv U h : EReal) :=
        sInf_le (mem_image_of_mem (fun t ↦ (unitDeriv U t : EReal)) hh)
      rw [hval] at h1; linarith [EReal.coe_le_coe_iff.mp h1]

/-- For any Bregman generator $U$, $\lim_{h \downarrow 0} h U'(h) = 0$. -/
theorem tendsto_mul_unitDeriv_nhdsGT_zero {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    Tendsto (fun h ↦ h * unitDeriv U h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [sub_self] using hU.tendsto_nhdsGT_zero.sub_const (U 0))
    (by simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const (unitDeriv U 1))
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hh ↦ by
      linarith [hU.sub_lt_mul_unitDeriv ⟨le_rfl, zero_le_one⟩ hh hh.1.ne])
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hh ↦ mul_le_mul_of_nonneg_left
      (hU.strictMonoOn_unitDeriv.monotoneOn hh ⟨zero_lt_one, le_rfl⟩ hh.2) hh.1.le)

/-! ### 3. Scalar Bregman Divergence $d_U : [0, 1] \times [0, 1] \to [0, \infty]$ -/

/-- Real-valued scalar Bregman divergence $d_U(r, r_0) = U(r) - U(r_0) - (r - r_0) U'(r_0)$ for
$r_0 \in (0, 1]$. -/
@[expose] noncomputable def scalarBregmanReal (U : ℝ → ℝ) (r r₀ : ℝ) : ℝ :=
  U r - U r₀ - (r - r₀) * unitDeriv U r₀

/-- Unfolding equation for `scalarBregmanReal`. -/
theorem scalarBregmanReal_def (U : ℝ → ℝ) (r r₀ : ℝ) :
    scalarBregmanReal U r r₀ = U r - U r₀ - (r - r₀) * unitDeriv U r₀ := rfl

/-- Extended-nonnegative-real scalar Bregman divergence $d_U : [0, 1] \times [0, 1] \to [0, \infty]$
obtained by continuous right-hand extension as $r_0 \downarrow 0$. -/
@[expose] noncomputable def scalarBregman (U : ℝ → ℝ) (r r₀ : ℝ) : ℝ≥0∞ :=
  if 0 < r₀ then ENNReal.ofReal (scalarBregmanReal U r r₀)
  else if r = 0 then 0
  else if unitDerivZero U = ⊥ then ⊤
  else ENNReal.ofReal (U r - U 0 - r * (unitDerivZero U).toReal)

/-- Unfolding equation for `scalarBregman`. -/
theorem scalarBregman_def (U : ℝ → ℝ) (r r₀ : ℝ) :
    scalarBregman U r r₀ =
      if 0 < r₀ then ENNReal.ofReal (scalarBregmanReal U r r₀)
      else if r = 0 then 0
      else if unitDerivZero U = ⊥ then ⊤
      else ENNReal.ofReal (U r - U 0 - r * (unitDerivZero U).toReal) := rfl

/-- Nonnegativity of `scalarBregmanReal` for $r \in [0, 1]$ and $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_nonneg {U : ℝ → ℝ} (hU : IsBregmanGen U) {r r₀ : ℝ}
    (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) : 0 ≤ scalarBregmanReal U r r₀ := by
  rcases eq_or_ne r r₀ with rfl | hne; · simp [scalarBregmanReal]
  · rw [scalarBregmanReal]; linarith [hU.sub_lt_mul_unitDeriv hr hr₀ hne]

/-- For $r \in [0, 1]$ and $r_0 \in (0, 1]$, `scalarBregmanReal U r r₀ = 0` iff $r = r_0$. -/
theorem scalarBregmanReal_eq_zero_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) {r r₀ : ℝ}
    (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) : scalarBregmanReal U r r₀ = 0 ↔ r = r₀ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, scalarBregmanReal]⟩
  by_contra hne; rw [scalarBregmanReal] at h0; linarith [hU.sub_lt_mul_unitDeriv hr hr₀ hne]

/-- Strict convexity of `r ↦ scalarBregmanReal U r r₀` on $[0, 1]$. -/
theorem strictConvexOn_scalarBregmanReal_left {U : ℝ → ℝ} (hU : IsBregmanGen U) (r₀ : ℝ) :
    StrictConvexOn ℝ (Icc 0 1) (fun r ↦ scalarBregmanReal U r r₀) :=
  (strictConvexOn_linear_comb hU.2.1 zero_lt_one (-unitDeriv U r₀)
    (-U r₀ + r₀ * unitDeriv U r₀)).congr fun _ _ ↦ by simp only [scalarBregmanReal]; ring

/-- Continuity of `r ↦ scalarBregmanReal U r r₀` on $[0, 1]$. -/
theorem continuousOn_scalarBregmanReal_left {U : ℝ → ℝ} (hU : IsBregmanGen U) (r₀ : ℝ) :
    ContinuousOn (fun r ↦ scalarBregmanReal U r r₀) (Icc 0 1) :=
  (hU.1.sub continuousOn_const).sub
    ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)

/-- For $r_0 > 0$, `scalarBregman U r r₀` equals `ENNReal.ofReal (scalarBregmanReal U r r₀)`. -/
theorem scalarBregman_of_pos {U : ℝ → ℝ} {r r₀ : ℝ} (hr₀ : 0 < r₀) :
    scalarBregman U r r₀ = ENNReal.ofReal (scalarBregmanReal U r r₀) := by simp [scalarBregman, hr₀]

/-- At $(0, 0)$, the extended scalar Bregman divergence vanishes. -/
@[simp]
theorem scalarBregman_zero_zero (U : ℝ → ℝ) : scalarBregman U 0 0 = 0 := by simp [scalarBregman]

private lemma tendsto_unitDeriv_nhdsGT_zero_real {U : ℝ → ℝ} (hU : IsBregmanGen U)
    (hbot : unitDerivZero U ≠ ⊥) :
    Tendsto (unitDeriv U) (𝓝[>] 0) (𝓝 (unitDerivZero U).toReal) := by
  have ht := tendsto_unitDeriv_nhdsGT_zero hU
  rw [← EReal.coe_toReal (unitDerivZero_lt_top U).ne hbot] at ht; exact EReal.tendsto_coe.mp ht

/-- For $r \in [0, 1]$, $d_U(r, r_0) \to d_U(r, 0)$ in $[0, \infty]$ as $r_0 \downarrow 0$. -/
theorem tendsto_scalarBregman_nhdsGT_zero {U : ℝ → ℝ} (hU : IsBregmanGen U) {r : ℝ}
    (hr : r ∈ Icc 0 1) :
    Tendsto (fun r₀ ↦ scalarBregman U r r₀) (𝓝[>] 0) (𝓝 (scalarBregman U r 0)) := by
  have heq : (fun r₀ ↦ scalarBregman U r r₀) =ᶠ[𝓝[>] 0]
      fun r₀ ↦ ENNReal.ofReal (U r - U r₀ + r₀ * unitDeriv U r₀ - r * unitDeriv U r₀) := by
    filter_upwards [self_mem_nhdsWithin] with r₀ (hr₀ : 0 < r₀)
    rw [scalarBregman_of_pos hr₀, scalarBregmanReal]; congr 1; ring
  rw [tendsto_congr' heq]
  have hbase : Tendsto (fun r₀ ↦ U r - U r₀ + r₀ * unitDeriv U r₀) (𝓝[>] 0) (𝓝 (U r - U 0)) := by
    simpa using ((tendsto_const_nhds (x := U r)).sub hU.tendsto_nhdsGT_zero).add
      (tendsto_mul_unitDeriv_nhdsGT_zero hU)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [scalarBregman_zero_zero, zero_mul, sub_zero]
    simpa [Function.comp_def, sub_self] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbase
  · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    by_cases hbot : unitDerivZero U = ⊥
    · rw [show scalarBregman U r 0 = ⊤ by simp [scalarBregman, hr0, hbot]]
      have hatTop : Tendsto (fun r₀ ↦ -r * unitDeriv U r₀) (𝓝[>] 0) atTop := by
        simpa [mul_neg, neg_mul] using
          (tendsto_neg_atBot_atTop.comp ((unitDerivZero_eq_bot_iff hU).mp hbot)).const_mul_atTop
            hr_pos
      exact ENNReal.tendsto_ofReal_atTop.comp ((hbase.add_atTop hatTop).congr fun _ ↦ by ring)
    · rw [show scalarBregman U r 0 = ENNReal.ofReal (U r - U 0 - r * (unitDerivZero U).toReal) by
        simp [scalarBregman, hr0, hbot]]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hbase.sub ((tendsto_const_nhds (x := r)).mul (tendsto_unitDeriv_nhdsGT_zero_real hU hbot)))

/-- For $r \in [0, 1]$, `scalarBregman U r 0 = 0` holds iff $r = 0$. -/
theorem scalarBregman_zero_right_eq_zero_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) {r : ℝ}
    (hr : r ∈ Icc 0 1) : scalarBregman U r 0 = 0 ↔ r = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hr0; have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  by_cases hbot : unitDerivZero U = ⊥
  · simp [scalarBregman, hr0, hbot] at h0
  · simp only [scalarBregman, lt_irrefl, ↓reduceIte, hr0, hbot, ENNReal.ofReal_eq_zero] at h0
    let c := (unitDerivZero U).toReal; let s := r / 2
    have hs_lt : s < r := half_lt_self hr_pos
    have hs_Ioc : s ∈ Ioc 0 1 := ⟨half_pos hr_pos, hs_lt.le.trans hr.2⟩
    have hc_le : c ≤ unitDeriv U s := by
      refine EReal.coe_le_coe_iff.mp ?_
      rw [EReal.coe_toReal (unitDerivZero_lt_top U).ne hbot]
      exact sInf_le (mem_image_of_mem _ hs_Ioc)
    have hsr := hU.sub_lt_mul_unitDeriv hr hs_Ioc hs_lt.ne'
    have hs_lim : 0 ≤ U s - U 0 - s * c := by
      have hbase_s := ((tendsto_const_nhds (x := U s)).sub hU.tendsto_nhdsGT_zero).add
        (tendsto_mul_unitDeriv_nhdsGT_zero hU)
      refine ge_of_tendsto ((by simpa using hbase_s :
        Tendsto (fun r₀ ↦ U s - U r₀ + r₀ * unitDeriv U r₀) (𝓝[>] 0) (𝓝 (U s - U 0))).sub
          ((tendsto_const_nhds (x := s)).mul (tendsto_unitDeriv_nhdsGT_zero_real hU hbot))) ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r₀ hr₀
      have hnn := scalarBregmanReal_nonneg hU (Ioc_subset_Icc_self hs_Ioc) hr₀
      rw [scalarBregmanReal] at hnn; linarith
    have hmul := mul_le_mul_of_nonneg_left hc_le (sub_pos.mpr hs_lt).le
    change U r - U 0 - r * c ≤ 0 at h0; linarith

/-- Joint definiteness on $[0, 1] \times [0, 1]$: `scalarBregman U r r₀ = 0` iff $r = r_0$. -/
theorem scalarBregman_eq_zero_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) {r r₀ : ℝ}
    (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Icc 0 1) : scalarBregman U r r₀ = 0 ↔ r = r₀ := by
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
  · exact scalarBregman_zero_right_eq_zero_iff hU hr
  · rw [scalarBregman_of_pos hr₀_pos, ENNReal.ofReal_eq_zero]
    have hnn := scalarBregmanReal_nonneg hU hr ⟨hr₀_pos, hr₀.2⟩
    refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
    · exact (scalarBregmanReal_eq_zero_iff hU hr ⟨hr₀_pos, hr₀.2⟩).mp (le_antisymm hle hnn)
    · rw [(scalarBregmanReal_eq_zero_iff hU hr ⟨hr₀_pos, hr₀.2⟩).mpr h]

/-- Existence of $r \in (0, 1]$ with $d_U(r, 0) = \infty$ is equivalent to $U'(0) = -\infty$. -/
theorem exists_scalarBregman_zero_eq_top_iff (U : ℝ → ℝ) :
    (∃ r ∈ Ioc 0 1, scalarBregman U r 0 = ⊤) ↔ unitDerivZero U = ⊥ :=
  ⟨fun ⟨r, hr, htop⟩ ↦ by by_contra hbot; simp [scalarBregman, hr.1.ne', hbot] at htop,
    fun hbot ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [scalarBregman, hbot]⟩⟩

/-! ### 4. Regular Bregman Generators, Inverse Derivative $e_U$, $R_U$, and $\nu_U$ -/

/-- Regularity assumptions on a Bregman generator $U : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$:
$U \in C([0, 1]) \cap C^1((0, 1]) \cap C^2((0, 1))$, $U'' > 0$ on $(0, 1)$,
$\lim_{h \downarrow 0} U'(h) = -\infty$, and $r \mapsto r U''(r)$ non-decreasing on $(0, 1)$. -/
@[expose] def IsRegularBregmanGen (U : ℝ → ℝ) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
    (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) ∧ Tendsto (unitDeriv U) (𝓝[>] 0) atBot ∧
    MonotoneOn (fun r ↦ r * iteratedDeriv 2 U r) (Ioo 0 1)

/-- Definitional equality for `IsRegularBregmanGen`. -/
theorem isRegularBregmanGen_def (U : ℝ → ℝ) :
    IsRegularBregmanGen U =
      (ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) ∧ Tendsto (unitDeriv U) (𝓝[>] 0) atBot ∧
        MonotoneOn (fun r ↦ r * iteratedDeriv 2 U r) (Ioo 0 1)) := rfl

/-- Logical characterization of `IsRegularBregmanGen`. -/
@[simp, grind =]
theorem isRegularBregmanGen_iff {U : ℝ → ℝ} :
    IsRegularBregmanGen U ↔
      ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) ∧ Tendsto (unitDeriv U) (𝓝[>] 0) atBot ∧
        MonotoneOn (fun r ↦ r * iteratedDeriv 2 U r) (Ioo 0 1) := Iff.rfl

private lemma continuousOn_iteratedDeriv_Ioo {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m ≤ n) :
    ContinuousOn (iteratedDeriv m U) (Ioo 0 1) :=
  (hU.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hmn) isOpen_Ioo.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm

private lemma hasDerivAt_iteratedDeriv_Ioo {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m < n) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (iteratedDeriv m U) (iteratedDeriv (m + 1) U r) r := by
  have hd_at := (hU.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hmn)
    isOpen_Ioo.uniqueDiffOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  rw [iteratedDeriv_succ]
  exact (hd_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hr)
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)).hasDerivAt

private lemma hasDerivAt_deriv_Ioo {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt (deriv U) (iteratedDeriv 2 U r) r := by
  simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_Ioo (n := 2) (m := 1) hU (by omega) hr

private lemma hasDerivAt_self_Ioo {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt U (deriv U r) r := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo (n := 2) (m := 0) hU (by omega) hr

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f D) (hf' : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hf'₀ : ∀ x ∈ interior D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD hf
    (fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [(hf' x hx).deriv]; exact hf'₀ x hx

/-- Every regular Bregman generator is a Bregman generator (`StrictConvexOn` follows from
$U'' > 0$ on $(0, 1)$ and continuity on $[0, 1]$). -/
theorem IsRegularBregmanGen.isBregmanGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    IsBregmanGen U :=
  ⟨hU.1, strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hU.1
    (by rw [interior_Icc, ← iteratedDeriv_eq_iterate]; exact hU.2.2.2.1), hU.2.1⟩

/-- Every regular Bregman generator satisfies $U'(0) = -\infty$ (`unitDerivZero U = ⊥`). -/
theorem IsRegularBregmanGen.unitDerivZero_eq_bot {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    unitDerivZero U = ⊥ :=
  (unitDerivZero_eq_bot_iff hU.isBregmanGen).mpr hU.2.2.2.2.1

/-- Under `IsRegularBregmanGen`, the image of $(0, 1]$ under `unitDeriv U` is $(-\infty, U'(1)]$. -/
theorem image_unitDeriv_Ioc {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    unitDeriv U '' Ioc 0 1 = Iic (unitDeriv U 1) := by
  have hB := hU.isBregmanGen; ext τ
  refine ⟨fun ⟨r, hr, heq⟩ ↦ heq ▸ hB.strictMonoOn_unitDeriv.monotoneOn hr ⟨zero_lt_one, le_rfl⟩
    hr.2, fun (hτ : τ ≤ unitDeriv U 1) ↦ ?_⟩
  obtain ⟨a, haτ, ha⟩ := ((hU.2.2.2.2.1.eventually (eventually_le_atBot τ)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨r, hr, hr_eq⟩ := intermediate_value_Icc ha.2
    (hB.continuousOn_unitDeriv.mono fun r hr ↦ ⟨lt_of_lt_of_le ha.1 hr.1, hr.2⟩) ⟨haτ, hτ⟩
  exact ⟨r, ⟨lt_of_lt_of_le ha.1 hr.1, hr.2⟩, hr_eq⟩

/-- Inverse function $e_U : \mathbb{R} \to \mathbb{R}$ of $U' : (0, 1] \to (-\infty, U'(1)]$. -/
@[expose] noncomputable def derivInv (U : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Function.invFunOn (unitDeriv U) (Ioc 0 1) τ

/-- Unfolding equation for `derivInv`. -/
theorem derivInv_def (U : ℝ → ℝ) (τ : ℝ) :
    derivInv U τ = Function.invFunOn (unitDeriv U) (Ioc 0 1) τ := rfl

/-- For $\tau \le U'(1)$, $e_U(\tau) \in (0, 1]$. -/
theorem derivInv_mem_Ioc {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {τ : ℝ}
    (hτ : τ ≤ unitDeriv U 1) : derivInv U τ ∈ Ioc 0 1 := by
  have hmem : τ ∈ unitDeriv U '' Ioc 0 1 := by rw [image_unitDeriv_Ioc hU]; exact hτ
  rcases hmem with ⟨r, hr, hr_eq⟩; exact Function.invFunOn_mem ⟨r, hr, hr_eq⟩

/-- Right-inverse identity $U'(e_U(\tau)) = \tau$ for $\tau \le U'(1)$. -/
theorem unitDeriv_derivInv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {τ : ℝ}
    (hτ : τ ≤ unitDeriv U 1) : unitDeriv U (derivInv U τ) = τ := by
  have hmem : τ ∈ unitDeriv U '' Ioc 0 1 := by rw [image_unitDeriv_Ioc hU]; exact hτ
  rcases hmem with ⟨r, hr, hr_eq⟩; exact Function.invFunOn_eq ⟨r, hr, hr_eq⟩

/-- Left-inverse identity $e_U(U'(r)) = r$ for $r \in (0, 1]$. -/
theorem derivInv_unitDeriv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    derivInv U (unitDeriv U r) = r :=
  hU.isBregmanGen.strictMonoOn_unitDeriv.injOn
    (Function.invFunOn_apply_mem hr) hr (Function.invFunOn_apply_eq hr)

/-- Strict monotonicity of $e_U$ on $(-\infty, U'(1)]$. -/
theorem strictMonoOn_derivInv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    StrictMonoOn (derivInv U) (Iic (unitDeriv U 1)) := fun _ hτ₁ _ hτ₂ hlt ↦ by
  by_contra hle; push Not at hle
  have hle' := hU.isBregmanGen.strictMonoOn_unitDeriv.monotoneOn
    (derivInv_mem_Ioc hU hτ₂) (derivInv_mem_Ioc hU hτ₁) hle
  rw [unitDeriv_derivInv hU hτ₁, unitDeriv_derivInv hU hτ₂] at hle'; linarith

/-- Monotonicity of $e_U$ on $(-\infty, U'(1)]$. -/
theorem monotoneOn_derivInv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    MonotoneOn (derivInv U) (Iic (unitDeriv U 1)) :=
  (strictMonoOn_derivInv hU).monotoneOn

private lemma strictMonoOn_symmSlopeDiff {U : ℝ → ℝ} (hB : IsBregmanGen U) :
    StrictMonoOn (fun r ↦ unitDeriv U r - unitDeriv U (1 - r)) (Ico (1 / 2 : ℝ) 1) :=
  fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  have h1r₂ : 1 - r₂ ∈ Ioc 0 1 := ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
  have h1r₁ : 1 - r₁ ∈ Ioc 0 1 := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
  have h1 := hB.strictMonoOn_unitDeriv ⟨by linarith [hr₁.1], hr₁.2.le⟩
    ⟨by linarith [hr₂.1], hr₂.2.le⟩ hlt
  have h2 := hB.strictMonoOn_unitDeriv h1r₂ h1r₁ (by linarith)
  change unitDeriv U r₁ - unitDeriv U (1 - r₁) < unitDeriv U r₂ - unitDeriv U (1 - r₂); linarith

/-- For a regular Bregman generator $U$ and $D \ge 0$, there exists a unique $R \in [1/2, 1)$
satisfying $U'(R) - U'(1 - R) = D$. -/
theorem existsUnique_radiusParamScalar {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {D : ℝ}
    (hD : 0 ≤ D) : ∃! R, R ∈ Ico (1 / 2 : ℝ) 1 ∧ unitDeriv U R - unitDeriv U (1 - R) = D := by
  have hB := hU.isBregmanGen; have hsm := strictMonoOn_symmSlopeDiff hB
  suffices hex : ∃ R ∈ Ico (1 / 2 : ℝ) 1, unitDeriv U R - unitDeriv U (1 - R) = D by
    rcases hex with ⟨R, hR, hRD⟩
    exact ⟨R, ⟨hR, hRD⟩, fun R' ⟨hR', hR'D⟩ ↦ hsm.injOn hR' hR (hR'D.trans hRD.symm)⟩
  rcases eq_or_lt_of_le hD with hD0 | hD_pos
  · exact ⟨1 / 2, ⟨le_rfl, by norm_num⟩, by linarith⟩
  · have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousAt (x := (1 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun _ (hr : _ < 1) ↦ sub_pos.mpr hr⟩
    obtain ⟨b, hb_bot, hb_mem⟩ := (((hU.2.2.2.2.1.comp hsub).eventually
      (eventually_le_atBot (unitDeriv U (1 / 2) - D))).and
      (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    change unitDeriv U (1 - b) ≤ unitDeriv U (1 / 2) - D at hb_bot
    have hb_ge := hB.strictMonoOn_unitDeriv.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hb_mem.1], hb_mem.2.le⟩ hb_mem.1.le
    let φ := fun r : ℝ ↦ unitDeriv U r - unitDeriv U (1 - r)
    have hsub_b : Icc (1 / 2) b ⊆ Ioc 0 1 := fun r hr ↦
      ⟨by linarith [hr.1], hr.2.trans hb_mem.2.le⟩
    have hcont : ContinuousOn φ (Icc (1 / 2) b) :=
      (hB.continuousOn_unitDeriv.mono hsub_b).sub
        (hB.continuousOn_unitDeriv.comp (continuousOn_const.sub continuousOn_id) fun r hr ↦
          ⟨by linarith [hr.2, hb_mem.2], by linarith [hr.1]⟩)
    obtain ⟨R, hR_Icc, hRD⟩ := intermediate_value_Icc hb_mem.1.le hcont
      (show D ∈ Icc (φ (1 / 2)) (φ b) from
        ⟨by simp only [φ]; norm_num; exact hD_pos.le, by simp only [φ]; linarith⟩)
    exact ⟨R, ⟨hR_Icc.1, hR_Icc.2.trans_lt hb_mem.2⟩, hRD⟩

/-- Scalar radius parameter $R_U(D) \in [1/2, 1)$ solving $U'(R) - U'(1 - R) = D$. -/
@[expose] noncomputable def radiusParamScalar (U : ℝ → ℝ) (D : ℝ) : ℝ :=
  Function.invFunOn (fun R ↦ unitDeriv U R - unitDeriv U (1 - R)) (Ico (1 / 2 : ℝ) 1) D

/-- For $D \ge 0$, `radiusParamScalar U D ∈ Ico (1 / 2) 1`. -/
theorem radiusParamScalar_mem_Ico {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {D : ℝ} (hD : 0 ≤ D) :
    radiusParamScalar U D ∈ Ico (1 / 2 : ℝ) 1 := by
  obtain ⟨R, ⟨hR, hRD⟩, _⟩ := existsUnique_radiusParamScalar hU hD
  exact Function.invFunOn_mem (f := fun r ↦ unitDeriv U r - unitDeriv U (1 - r)) ⟨R, hR, hRD⟩

/-- Defining equation $U'(R_U(D)) - U'(1 - R_U(D)) = D$ for $D \ge 0$. -/
theorem radiusParamScalar_spec {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {D : ℝ} (hD : 0 ≤ D) :
    unitDeriv U (radiusParamScalar U D) - unitDeriv U (1 - radiusParamScalar U D) = D := by
  obtain ⟨R, ⟨hR, hRD⟩, _⟩ := existsUnique_radiusParamScalar hU hD
  exact Function.invFunOn_eq (f := fun r ↦ unitDeriv U r - unitDeriv U (1 - r)) ⟨R, hR, hRD⟩

/-- Uniqueness characterization of `radiusParamScalar U D`. -/
theorem radiusParamScalar_eq {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R D : ℝ}
    (hR : R ∈ Ico (1 / 2 : ℝ) 1) (hRD : unitDeriv U R - unitDeriv U (1 - R) = D) :
    radiusParamScalar U D = R := by
  have hex : ∃ R' ∈ Ico (1 / 2 : ℝ) 1,
      (fun r ↦ unitDeriv U r - unitDeriv U (1 - r)) R' = D := ⟨R, hR, hRD⟩
  exact (strictMonoOn_symmSlopeDiff hU.isBregmanGen).injOn
    (Function.invFunOn_mem hex) hR ((Function.invFunOn_eq hex).trans hRD.symm)

/-- When $D > 0$, `radiusParamScalar U D` lies strictly inside $(1/2, 1)$. -/
theorem radiusParamScalar_mem_Ioo {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {D : ℝ} (hD : 0 < D) :
    radiusParamScalar U D ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hmem := radiusParamScalar_mem_Ico hU hD.le
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
  have hspec := radiusParamScalar_spec hU hD.le; rw [← heq] at hspec; norm_num at hspec; linarith

/-- At $D = 0$, `radiusParamScalar U 0 = 1 / 2`. -/
theorem radiusParamScalar_zero {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    radiusParamScalar U 0 = 1 / 2 :=
  radiusParamScalar_eq hU ⟨le_rfl, by norm_num⟩ (by norm_num)

/-- Scalar curvature bound $\nu_U(R) := \sup_{r \in (0, R]} (U'(1 - r) + r U''(r))$. -/
@[expose] noncomputable def curvatureBoundScalar (U : ℝ → ℝ) (R : ℝ) : ℝ :=
  sSup ((fun r ↦ unitDeriv U (1 - r) + r * iteratedDeriv 2 U r) '' Ioc 0 R)

/-- Unfolding equation for `curvatureBoundScalar`. -/
theorem curvatureBoundScalar_def (U : ℝ → ℝ) (R : ℝ) :
    curvatureBoundScalar U R =
      sSup ((fun r ↦ unitDeriv U (1 - r) + r * iteratedDeriv 2 U r) '' Ioc 0 R) := rfl

private lemma curvatureTerm_le {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R r : ℝ}
    (hR : R ∈ Ioo 0 1) (hr : r ∈ Ioc 0 R) :
    unitDeriv U (1 - r) + r * iteratedDeriv 2 U r ≤ unitDeriv U 1 + R * iteratedDeriv 2 U R := by
  have h1r : 1 - r ∈ Ioc 0 1 := ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩
  have h1 := hU.isBregmanGen.strictMonoOn_unitDeriv.monotoneOn h1r ⟨zero_lt_one, le_rfl⟩
    (by linarith [hr.1])
  linarith [hU.2.2.2.2.2 ⟨hr.1, hr.2.trans_lt hR.2⟩ hR hr.2]

/-- For a regular Bregman generator $U$ and $R \in (0, 1)$, the set of values
$U'(1 - r) + r U''(r)$ for $r \in (0, R]$ is bounded above. -/
theorem bddAbove_curvatureBoundScalar_image {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R : ℝ}
    (hR : R ∈ Ioo 0 1) :
    BddAbove ((fun r ↦ unitDeriv U (1 - r) + r * iteratedDeriv 2 U r) '' Ioc 0 R) :=
  ⟨unitDeriv U 1 + R * iteratedDeriv 2 U R, fun _ ⟨_, hr, heq⟩ ↦ heq ▸ curvatureTerm_le hU hR hr⟩

/-- Pointwise upper bound $U'(1 - r) + r U''(r) \le \nu_U(R)$ for $r \in (0, R]$. -/
theorem le_curvatureBoundScalar {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R r : ℝ}
    (hR : R ∈ Ioo 0 1) (hr : r ∈ Ioc 0 R) :
    unitDeriv U (1 - r) + r * iteratedDeriv 2 U r ≤ curvatureBoundScalar U R :=
  le_csSup (bddAbove_curvatureBoundScalar_image hU hR) (mem_image_of_mem _ hr)

/-- Explicit upper bound $\nu_U(R) \le U'(1) + R U''(R)$ for $R \in (0, 1)$. -/
theorem curvatureBoundScalar_le {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R : ℝ}
    (hR : R ∈ Ioo 0 1) : curvatureBoundScalar U R ≤ unitDeriv U 1 + R * iteratedDeriv 2 U R :=
  csSup_le ⟨_, mem_image_of_mem _ ⟨hR.1, le_rfl⟩⟩ fun _ ⟨_, hr, heq⟩ ↦
    heq ▸ curvatureTerm_le hU hR hr

/-- Lower bound $U'(1) \le \nu_U(R)$ for $R \in (0, 1)$, obtained as $r \downarrow 0$. -/
theorem unitDeriv_one_le_curvatureBoundScalar {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {R : ℝ}
    (hR : R ∈ Ioo 0 1) : unitDeriv U 1 ≤ curvatureBoundScalar U R := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] 0) (𝓝[Ioc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
      Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hr ↦
        ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  refine le_of_tendsto
    ((hU.isBregmanGen.continuousOn_unitDeriv 1 ⟨zero_lt_one, le_rfl⟩).tendsto.comp hsub) ?_
  filter_upwards [Ioc_mem_nhdsGT hR.1] with r hr
  have hpos := mul_pos hr.1 (hU.2.2.2.1 r ⟨hr.1, hr.2.trans_lt hR.2⟩)
  change unitDeriv U (1 - r) ≤ curvatureBoundScalar U R; linarith [le_curvatureBoundScalar hU hR hr]

/-! ### 5. Concavity Index $q_U, Q_U$ and Exponential Inverse-Derivative Bound -/

/-- Concavity index $q_U(r) := r U''(r) \limsup_{h \downarrow 0} h^{-1} (1/U''(r+h) - 1/U''(r))$
valued in $\overline{\mathbb{R}}$. -/
@[expose] noncomputable def concavityIndex (U : ℝ → ℝ) (r : ℝ) : EReal :=
  (r * iteratedDeriv 2 U r : EReal) *
    limsup (fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) : EReal))
      (𝓝[>] 0)

/-- Unfolding equation for `concavityIndex`. -/
theorem concavityIndex_def (U : ℝ → ℝ) (r : ℝ) :
    concavityIndex U r =
      (r * iteratedDeriv 2 U r : EReal) *
        limsup
          (fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) : EReal))
          (𝓝[>] 0) := rfl

/-- Supremum concavity index $Q_U := \sup_{r \in (0, 1)} q_U(r) \in \overline{\mathbb{R}}$. -/
@[expose] noncomputable def concavityIndexSup (U : ℝ → ℝ) : EReal :=
  sSup (concavityIndex U '' Ioo 0 1)

/-- Unfolding equation for `concavityIndexSup`. -/
theorem concavityIndexSup_def (U : ℝ → ℝ) :
    concavityIndexSup U = sSup (concavityIndex U '' Ioo 0 1) := rfl

/-- When $U \in C^3((0, 1))$ and $U''(r) > 0$ at $r \in (0, 1)$, the concavity index simplifies to
$q_U(r) = -r U'''(r) / U''(r)$. -/
theorem concavityIndex_of_contDiffOn_three {U : ℝ → ℝ} (hU : ContDiffOn ℝ 3 U (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Ioo 0 1) (hpos : 0 < iteratedDeriv 2 U r) :
    concavityIndex U r = ((-r * iteratedDeriv 3 U r / iteratedDeriv 2 U r : ℝ) : EReal) := by
  have hd_inv : HasDerivAt (fun x ↦ 1 / iteratedDeriv 2 U x)
      (-iteratedDeriv 3 U r / iteratedDeriv 2 U r ^ 2) r :=
    ((hasDerivAt_iteratedDeriv_Ioo (n := 3) (m := 2) hU (by omega) hr).inv
      hpos.ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ one_div _)
  have hsl : Tendsto
      (fun h ↦ (1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h)
      (𝓝[>] 0) (𝓝 (-iteratedDeriv 3 U r / iteratedDeriv 2 U r ^ 2)) :=
    hd_inv.tendsto_slope_zero_right.congr fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  rw [concavityIndex, (EReal.tendsto_coe.mpr hsl).limsup_eq, ← EReal.coe_mul, ← EReal.coe_mul]
  congr 1; field_simp [hpos.ne']

private lemma EReal.inv_mul_cancel_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  induction x with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  | coe y => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']

private noncomputable def EReal.mulPosOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x; invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv x := EReal.inv_mul_cancel_of_pos hc x
  right_inv x := by simpa [inv_inv] using EReal.inv_mul_cancel_of_pos (inv_pos.mpr hc) x
  map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
    have h' := mul_le_mul_of_nonneg_left (show (c : EReal) * a ≤ (c : EReal) * b from h)
      (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    rwa [EReal.inv_mul_cancel_of_pos hc a, EReal.inv_mul_cancel_of_pos hc b] at h',
    fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩

private lemma EReal.add_sub_cancel_coe (k : ℝ) (x : EReal) :
    x + (k : EReal) + ((-k : ℝ) : EReal) = x := by
  induction x with
  | bot => simp | top => simp
  | coe y => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private noncomputable def EReal.addRealOrderIso (k : ℝ) : EReal ≃o EReal where
  toFun x := x + (k : EReal); invFun x := x + ((-k : ℝ) : EReal)
  left_inv x := EReal.add_sub_cancel_coe k x
  right_inv x := by simpa [neg_neg] using EReal.add_sub_cancel_coe (-k) x
  map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
    have h' := add_le_add_left (show a + (k : EReal) ≤ b + (k : EReal) from h) ((-k : ℝ) : EReal)
    rwa [EReal.add_sub_cancel_coe k a, EReal.add_sub_cancel_coe k b] at h',
    fun h ↦ add_le_add_left h (k : EReal)⟩

private lemma EReal.limsup_const_mul_of_pos {f : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hc : 0 < c) :
    limsup (fun h ↦ ((c * f h : ℝ) : EReal)) l =
      (c : EReal) * limsup (fun h ↦ (f h : EReal)) l := by
  simpa [EReal.coe_mul] using
    (show (c : EReal) * limsup (fun h ↦ (f h : EReal)) l =
        limsup (fun h ↦ (c : EReal) * (f h : EReal)) l from
      (EReal.mulPosOrderIso c hc).limsup_apply (u := fun h ↦ (f h : EReal)) (f := l)).symm

private lemma EReal.limsup_add_tendsto {f k : ℝ → ℝ} {l : Filter ℝ} {k₀ : ℝ}
    (hk : Tendsto k l (𝓝 k₀)) :
    limsup (fun h ↦ ((f h + k h : ℝ) : EReal)) l =
      limsup (fun h ↦ (f h : EReal)) l + (k₀ : EReal) := by
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      limsup (fun h ↦ (f h : EReal)) l + ((k₀ - ε : ℝ) : EReal) ≤
          limsup (fun h ↦ ((f h + k h : ℝ) : EReal)) l ∧
        limsup (fun h ↦ ((f h + k h : ℝ) : EReal)) l ≤
          limsup (fun h ↦ (f h : EReal)) l + ((k₀ + ε : ℝ) : EReal) := fun ε hε ↦ by
    have hev := hk.eventually (Ioo_mem_nhds (by linarith : k₀ - ε < k₀) (by linarith : k₀ < k₀ + ε))
    have heq (d : ℝ) : limsup (fun h ↦ (f h : EReal)) l + (d : EReal) =
        limsup (fun h ↦ ((f h + d : ℝ) : EReal)) l := by
      simpa [EReal.coe_add] using
        (show limsup (fun h ↦ (f h : EReal)) l + (d : EReal) =
            limsup (fun h ↦ (f h : EReal) + (d : EReal)) l from
          (EReal.addRealOrderIso d).limsup_apply (u := fun h ↦ (f h : EReal)) (f := l))
    exact ⟨(heq (k₀ - ε)).trans_le (limsup_le_limsup
        (hev.mono fun _ hh ↦ EReal.coe_le_coe_iff.mpr (by linarith [hh.1]))),
      (limsup_le_limsup
        (hev.mono fun _ hh ↦ EReal.coe_le_coe_iff.mpr (by linarith [hh.2]))).trans_eq
        (heq (k₀ + ε)).symm⟩
  generalize limsup (fun h ↦ (f h : EReal)) l = L at hle_eps ⊢
  generalize limsup (fun h ↦ ((f h + k h : ℝ) : EReal)) l = M at hle_eps ⊢
  induction L with
  | bot => exact eq_bot_iff.mpr (by simpa using (hle_eps 1 zero_lt_one).2)
  | top =>
    have h1 := (hle_eps 1 zero_lt_one).1
    simp only [EReal.top_add_coe] at h1; exact top_le_iff.mp h1
  | coe a =>
    induction M with
    | bot => have h1 := (hle_eps 1 zero_lt_one).1; rw [← EReal.coe_add] at h1
             exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
    | top => have h2 := (hle_eps 1 zero_lt_one).2; rw [← EReal.coe_add] at h2
             exact absurd h2 (not_le_of_gt (EReal.coe_lt_top _))
    | coe m =>
      rw [← EReal.coe_add]; congr 1; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (hle_eps (((a + k₀) - m) / 2) (by linarith)).1
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
      · have h2 := (hle_eps ((m - (a + k₀)) / 2) (by linarith)).2
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2; linarith

private lemma EReal.mul_add_coe_of_pos {c b : ℝ} (hc : 0 < c) (A : EReal) :
    (c : EReal) * (A + (b : EReal)) = (c : EReal) * A + ((c * b : ℝ) : EReal) := by
  induction A with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hc, EReal.top_add_coe]
  | coe a => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private noncomputable def upperRightDini (g : ℝ → ℝ) (r : ℝ) : EReal :=
  limsup (fun h ↦ (((g (r + h) - g r) / h : ℝ) : EReal)) (𝓝[>] 0)

private lemma antitoneOn_Ioo_of_upperRightDini_nonpos {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo 0 1)) (hdini : ∀ r ∈ Ioo 0 1, upperRightDini g r ≤ 0) :
    AntitoneOn g (Ioo 0 1) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ ↦ g a) (B' := fun _ ↦ 0)
    (hg.mono hsub) le_rfl continuousOn_const
    (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (g a)) ?_ ⟨hab, le_rfl⟩
  intro x hx q hq
  have hev := eventually_lt_of_limsup_lt
    ((hdini x (hsub ⟨hx.1, hx.2.le⟩)).trans_lt (EReal.coe_pos.mpr hq))
  have hmap : Tendsto (fun z ↦ z - x) (𝓝[>] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (((continuous_id.continuousAt (x := x)).tendsto).sub_const x).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : x < z) using sub_pos.mpr hz
  refine Filter.Eventually.frequently ?_
  filter_upwards [hmap.eventually hev] with z hz
  simpa [slope_def_field] using EReal.coe_lt_coe_iff.mp hz

private noncomputable def invMulDeriv2 (U : ℝ → ℝ) (r : ℝ) : ℝ := 1 / (r * iteratedDeriv 2 U r)

private lemma continuousOn_invMulDeriv2 {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) : ContinuousOn (invMulDeriv2 U) (Ioo 0 1) :=
  continuousOn_const.div (continuousOn_id.mul (continuousOn_iteratedDeriv_Ioo hU le_rfl))
    fun x hx ↦ (mul_pos hx.1 (hpos x hx)).ne'

private lemma tendsto_add_nhdsGT_zero_Ioo {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun h ↦ r + h) (𝓝[>] 0) (𝓝[Ioo 0 1] r) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := r)).add
    (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
    Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2))
      fun _ hh ↦ ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩⟩

private lemma concavityIndex_eq_one_add_dini {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    concavityIndex U r =
      ((r / invMulDeriv2 U r : ℝ) : EReal) * upperRightDini (invMulDeriv2 U) r + 1 := by
  have hshift : Tendsto (fun h ↦ invMulDeriv2 U (r + h)) (𝓝[>] 0) (𝓝 (invMulDeriv2 U r)) :=
    ((continuousOn_invMulDeriv2 hU hpos) r hr).tendsto.comp (tendsto_add_nhdsGT_zero_Ioo hr)
  have heq : (fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) :
        EReal)) =ᶠ[𝓝[>] 0]
      fun h ↦ ((r * ((invMulDeriv2 U (r + h) - invMulDeriv2 U r) / h) +
        invMulDeriv2 U (r + h) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr.2)] with h hh
    congr 1; have hrh_mem : r + h ∈ Ioo 0 1 := ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩
    have hr_ne := hr.1.ne'; have hrh_ne := hrh_mem.1.ne'; have hh_ne := hh.1.ne'
    have hU_r := (hpos r hr).ne'; have hU_rh := (hpos (r + h) hrh_mem).ne'
    simp only [invMulDeriv2]; field_simp [hr_ne, hrh_ne, hh_ne, hU_r, hU_rh]; ring
  have hrU_pos : 0 < r * iteratedDeriv 2 U r := mul_pos hr.1 (hpos r hr)
  rw [concavityIndex, ← EReal.coe_mul, limsup_congr heq, EReal.limsup_add_tendsto hshift,
    EReal.limsup_const_mul_of_pos hr.1, EReal.mul_add_coe_of_pos hrU_pos,
    ← mul_assoc, ← EReal.coe_mul,
    show (r * iteratedDeriv 2 U r) * r = r / invMulDeriv2 U r by
      simp only [invMulDeriv2]; field_simp [hrU_pos.ne'],
    show (r * iteratedDeriv 2 U r) * invMulDeriv2 U r = 1 by
      simp only [invMulDeriv2, mul_one_div, div_self hrU_pos.ne'], EReal.coe_one]
  rfl

/-- Sharp upper-concavity characterization: for $U \in C^2((0, 1))$ with $U'' > 0$ on $(0, 1)$,
$Q_U \le 1$ holds if and only if $r \mapsto r U''(r)$ is non-decreasing on $(0, 1)$. -/
theorem concavityIndexSup_le_one_iff_monotoneOn {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) :
    concavityIndexSup U ≤ 1 ↔ MonotoneOn (fun r ↦ r * iteratedDeriv 2 U r) (Ioo 0 1) := by
  constructor
  · intro hle
    have hdini : ∀ r ∈ Ioo 0 1, upperRightDini (invMulDeriv2 U) r ≤ 0 := fun r hr ↦ by
      have hcr := (le_sSup (mem_image_of_mem _ hr)).trans hle
      rw [concavityIndex_eq_one_add_dini hU hpos hr] at hcr
      have hadd' := add_le_add_left hcr ((-1 : ℝ) : EReal)
      rw [← EReal.coe_one, EReal.add_sub_cancel_coe 1,
        show ((1 : ℝ) : EReal) + ((-1 : ℝ) : EReal) = 0 by rw [← EReal.coe_add]; norm_num] at hadd'
      have hc_pos : 0 < r / invMulDeriv2 U r :=
        div_pos hr.1 (one_div_pos.mpr (mul_pos hr.1 (hpos r hr)))
      have hmul := mul_le_mul_of_nonneg_left hadd' (EReal.coe_nonneg.mpr (inv_pos.mpr hc_pos).le)
      rwa [EReal.inv_mul_cancel_of_pos hc_pos, mul_zero] at hmul
    have hanti := antitoneOn_Ioo_of_upperRightDini_nonpos (continuousOn_invMulDeriv2 hU hpos) hdini
    exact fun a ha b hb hab ↦ (one_div_le_one_div (mul_pos hb.1 (hpos b hb))
      (mul_pos ha.1 (hpos a ha))).mp (hanti ha hb hab)
  · intro hmono; rw [concavityIndexSup, sSup_le_iff]; rintro _ ⟨r, hr, rfl⟩
    rw [concavityIndex_eq_one_add_dini hU hpos hr]
    have hdini : upperRightDini (invMulDeriv2 U) r ≤ 0 :=
      limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
        (Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2)) fun h hh ↦
          EReal.coe_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (one_div_le_one_div_of_le (mul_pos hr.1 (hpos r hr))
              (hmono hr ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩ (by linarith [hh.1]))))
            hh.1.le))
    have hc_nonneg : (0 : EReal) ≤ ((r / invMulDeriv2 U r : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (div_pos hr.1 (one_div_pos.mpr (mul_pos hr.1 (hpos r hr)))).le
    have hmul := mul_le_mul_of_nonneg_left hdini hc_nonneg; rw [mul_zero] at hmul
    simpa using add_le_add_left hmul (1 : EReal)

/-- Counterexample witnessing that without $\lim_{h \downarrow 0} U'(h) = -\infty$,
$U(r) = r^2$ satisfies $U \in C^2((0, 1))$, $U'' > 0$ on $(0, 1)$, and $r \mapsto r U''(r)$
non-decreasing on $(0, 1)$, while $Q_U = 0 \ne 1$. -/
theorem concavityIndexSup_sq_eq_zero :
    ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ 2) (Ioo 0 1) ∧
      (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 (fun r : ℝ ↦ r ^ 2) r) ∧
      MonotoneOn (fun r ↦ r * iteratedDeriv 2 (fun r : ℝ ↦ r ^ 2) r) (Ioo 0 1) ∧
      concavityIndexSup (fun r : ℝ ↦ r ^ 2) = 0 ∧
      concavityIndexSup (fun r : ℝ ↦ r ^ 2) ≠ 1 := by
  have hd1 : deriv (fun r : ℝ ↦ r ^ 2) = fun x ↦ 2 * x := by
    ext x; exact ((hasDerivAt_id x).pow 2).deriv.trans (by dsimp only [id]; ring)
  have hd2 : iteratedDeriv 2 (fun r : ℝ ↦ r ^ 2) = fun _ ↦ (2 : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext x; exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by ring)
  have hd3 : iteratedDeriv 3 (fun r : ℝ ↦ r ^ 2) = fun _ ↦ (0 : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]; ext; simp
  have hcd3 : ContDiffOn ℝ 3 (fun r : ℝ ↦ r ^ 2) (Ioo 0 1) := contDiffOn_id.pow 2
  have hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 (fun r : ℝ ↦ r ^ 2) r := fun r _ ↦ by
    rw [hd2]; norm_num
  have hq : concavityIndexSup (fun r : ℝ ↦ r ^ 2) = 0 := by
    have himg : concavityIndex (fun r : ℝ ↦ r ^ 2) '' Ioo 0 1 = {(0 : EReal)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun hy ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
      · rw [← h, concavityIndex_of_contDiffOn_three hcd3 hr (hpos r hr), hd2, hd3]; simp
      · rw [hy, concavityIndex_of_contDiffOn_three hcd3 ⟨by norm_num, by norm_num⟩
          (hpos (1 / 2) ⟨by norm_num, by norm_num⟩), hd2, hd3]; simp
    rw [concavityIndexSup, himg, sSup_singleton]
  exact ⟨contDiffOn_id.pow 2, hpos, fun a _ b _ hab ↦ by rw [hd2]; linarith,
    hq, by rw [hq]; exact zero_ne_one⟩

/-- When $U \in C^2((0, 1))$ satisfies $U'' > 0$ on $(0, 1)$ and $\lim_{h \downarrow 0} U'(h) =
-\infty$, the supremum concavity index satisfies $1 \le Q_U$. -/
theorem one_le_concavityIndexSup {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hbot : Tendsto (unitDeriv U) (𝓝[>] 0) atBot) : 1 ≤ concavityIndexSup U := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, _, hle_δ⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ concavityIndexSup U ≤ ((1 - δ : ℝ) : EReal) := by
    generalize hQ : concavityIndexSup U = Q at hlt
    induction Q with
    | bot => exact ⟨1 / 2, by norm_num, by norm_num, bot_le⟩
    | top => exact (not_top_lt hlt).elim
    | coe q =>
      have hq : q < 1 := EReal.coe_lt_coe_iff.mp (by simpa using hlt)
      refine ⟨min (1 / 2) ((1 - q) / 2), lt_min (by norm_num) (by linarith),
        (min_le_left _ _).trans_lt (by norm_num), EReal.coe_le_coe_iff.mpr ?_⟩
      linarith [min_le_right (1 / 2) ((1 - q) / 2)]
  let g := invMulDeriv2 U; have hg_cont := continuousOn_invMulDeriv2 hU hpos
  let G : ℝ → ℝ := fun r ↦ r ^ δ * g r
  have hG_cont : ContinuousOn G (Ioo 0 1) :=
    (ContinuousOn.rpow_const (continuousOn_id' (Ioo 0 1)) fun x hx ↦ Or.inl hx.1.ne').mul hg_cont
  have hG_dini : ∀ r ∈ Ioo 0 1, upperRightDini G r ≤ 0 := fun r hr ↦ by
    have hcr := (le_sSup (mem_image_of_mem _ hr)).trans hle_δ
    rw [concavityIndex_eq_one_add_dini hU hpos hr] at hcr
    have hadd := add_le_add_left hcr ((-1 : ℝ) : EReal)
    rw [← EReal.coe_one, EReal.add_sub_cancel_coe 1, ← EReal.coe_add,
      show (1 - δ : ℝ) + -1 = -δ by ring] at hadd
    have hg_pos : 0 < g r := one_div_pos.mpr (mul_pos hr.1 (hpos r hr))
    have hc_pos : 0 < r / g r := div_pos hr.1 hg_pos
    have hdini_g : upperRightDini g r ≤ ((-δ * g r / r : ℝ) : EReal) := by
      have hm := mul_le_mul_of_nonneg_left hadd (EReal.coe_nonneg.mpr (inv_pos.mpr hc_pos).le)
      rwa [EReal.inv_mul_cancel_of_pos hc_pos, ← EReal.coe_mul,
        show (r / g r)⁻¹ * -δ = -δ * g r / r by field_simp [hr.1.ne', hg_pos.ne']] at hm
    have hrpow_pos : 0 < r ^ δ := Real.rpow_pos_of_pos hr.1 δ
    have hsl_rpow : Tendsto (fun h ↦ ((r + h) ^ δ - r ^ δ) / h)
        (𝓝[>] 0) (𝓝 (δ * r ^ (δ - 1))) :=
      ((by simpa using (hasDerivAt_id r).rpow_const (Or.inl hr.1.ne') :
        HasDerivAt (fun x : ℝ ↦ x ^ δ) (δ * r ^ (δ - 1)) r).tendsto_slope_zero_right).congr
        fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hk_lim : Tendsto (fun h ↦ (((r + h) ^ δ - r ^ δ) / h) * g (r + h))
        (𝓝[>] 0) (𝓝 (δ * r ^ (δ - 1) * g r)) :=
      hsl_rpow.mul ((hg_cont r hr).tendsto.comp (tendsto_add_nhdsGT_zero_Ioo hr))
    have heq_G : (fun h ↦ (((G (r + h) - G r) / h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
        fun h ↦ ((r ^ δ * ((g (r + h) - g r) / h) +
          (((r + h) ^ δ - r ^ δ) / h) * g (r + h) : ℝ) : EReal) :=
      Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
        simp only [G]; congr 1; field_simp [hh.ne']; ring
    rw [upperRightDini, limsup_congr heq_G, EReal.limsup_add_tendsto hk_lim,
      EReal.limsup_const_mul_of_pos hrpow_pos]
    have hmul_le : ((r ^ δ : ℝ) : EReal) * upperRightDini g r ≤
        ((r ^ δ * (-δ * g r / r) : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hdini_g (EReal.coe_nonneg.mpr hrpow_pos.le)
    refine (add_le_add_left hmul_le _).trans ?_
    rw [← EReal.coe_add, EReal.coe_nonpos]
    have hrp : r ^ δ / r = r ^ (δ - 1) := by rw [Real.rpow_sub hr.1, Real.rpow_one]
    calc r ^ δ * (-δ * g r / r) + δ * r ^ (δ - 1) * g r
        = -δ * (r ^ δ / r) * g r + δ * r ^ (δ - 1) * g r := by ring
      _ ≤ 0 := by rw [hrp]; linarith
  have hG_anti := antitoneOn_Ioo_of_upperRightDini_nonpos hG_cont hG_dini
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hG_half_pos : 0 < G (1 / 2) := mul_pos (Real.rpow_pos_of_pos (by norm_num) δ)
    (one_div_pos.mpr (mul_pos (by norm_num) (hpos (1 / 2) hhalf_mem)))
  let C : ℝ := (G (1 / 2))⁻¹; have hC_pos : 0 < C := inv_pos.mpr hG_half_pos
  let H : ℝ → ℝ := fun x ↦ deriv U x - (C / δ) * x ^ δ
  have hH_anti : AntitoneOn H (Ioo 0 (1 / 2)) := fun a ha b hb hab ↦ by
    have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx ↦
      ⟨lt_of_lt_of_le ha.1 hx.1, (hx.2.trans_lt hb.2).trans (by norm_num)⟩
    have hd1 : ContinuousOn (deriv U) (Ioo 0 1) := by
      simpa [iteratedDeriv_one] using continuousOn_iteratedDeriv_Ioo hU (by omega : 1 ≤ 2)
    refine antitoneOn_of_hasDerivAt_nonpos (convex_Icc a b) ((hd1.mono hsub).sub
        (continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id' (Icc a b))
          fun x hx ↦ Or.inl (hsub hx).1.ne')))
      (f' := fun x ↦ iteratedDeriv 2 U x - C * x ^ (δ - 1)) ?_ ?_ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro x hx; rw [interior_Icc] at hx; have hx_Ioo : x ∈ Ioo 0 1 := hsub ⟨hx.1.le, hx.2.le⟩
      have hd_base : HasDerivAt (fun y : ℝ ↦ y ^ δ) (δ * x ^ (δ - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (Or.inl hx_Ioo.1.ne')
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (C / δ) * y ^ δ) (C * x ^ (δ - 1)) x := by
        have h1 := hd_base.const_mul (C / δ)
        rwa [show (C / δ) * (δ * x ^ (δ - 1)) = C * x ^ (δ - 1) by field_simp [hδ_pos.ne']] at h1
      exact (hasDerivAt_deriv_Ioo hU hx_Ioo).fun_sub hd_pow
    · intro x hx; rw [interior_Icc] at hx; have hx_Ioo : x ∈ Ioo 0 1 := hsub ⟨hx.1.le, hx.2.le⟩
      have hG_le := hG_anti hx_Ioo hhalf_mem (hx.2.le.trans hb.2.le)
      have hGx_eq : G x = x ^ (δ - 1) / iteratedDeriv 2 U x := by
        simp only [G, g, invMulDeriv2, Real.rpow_sub hx_Ioo.1, Real.rpow_one]
        field_simp [hx_Ioo.1.ne', (hpos x hx_Ioo).ne']
      rw [hGx_eq, le_div_iff₀ (hpos x hx_Ioo)] at hG_le
      have hmul := mul_le_mul_of_nonneg_left hG_le hC_pos.le
      have hCG : C * (G (1 / 2) * iteratedDeriv 2 U x) = iteratedDeriv 2 U x := by
        simp only [C]; field_simp [hG_half_pos.ne']
      linarith
  obtain ⟨r, hr_lt, hr_mem⟩ := ((hbot.eventually (eventually_lt_atBot (H (1 / 4)))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hH_le := hH_anti ⟨hr_mem.1, hr_mem.2.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩
    hr_mem.2.le
  have hpow_nonneg := mul_nonneg (div_nonneg hC_pos.le hδ_pos.le) (Real.rpow_nonneg hr_mem.1.le δ)
  rw [unitDeriv_eq_deriv_of_mem_Ioo ⟨hr_mem.1, hr_mem.2.trans (by norm_num)⟩] at hr_lt
  simp only [H] at hH_le; linarith

/-- Sharp equality characterization under $U'(0) = -\infty$: for $U \in C^2((0, 1))$ satisfying
$U'' > 0$ on $(0, 1)$ and $\lim_{h \downarrow 0} U'(h) = -\infty$, $Q_U = 1$ holds if and only if
$r \mapsto r U''(r)$ is non-decreasing on $(0, 1)$. -/
theorem concavityIndexSup_eq_one_iff_monotoneOn {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (hpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hbot : Tendsto (unitDeriv U) (𝓝[>] 0) atBot) :
    concavityIndexSup U = 1 ↔ MonotoneOn (fun r ↦ r * iteratedDeriv 2 U r) (Ioo 0 1) := by
  rw [← concavityIndexSup_le_one_iff_monotoneOn hU hpos]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_concavityIndexSup hU hpos hbot)⟩

/-- Exponential upper bound on the inverse derivative $e_U$: for any regular Bregman generator $U$,
there exist $l > 0$ and $\mu \in \mathbb{R}$ such that
$e_U(\tau) \le \exp(l^{-1} (\tau - \mu))$ for all $\tau \le U'(1)$. -/
theorem exists_derivInv_le_exp {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    ∃ l > 0, ∃ μ : ℝ, ∀ τ ≤ unitDeriv U 1, derivInv U τ ≤ Real.exp (l⁻¹ * (τ - μ)) := by
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let l : ℝ := (1 / 2) * iteratedDeriv 2 U (1 / 2)
  have hl_pos : 0 < l := mul_pos (by norm_num) (hU.2.2.2.1 (1 / 2) hhalf_Ioo)
  let μ : ℝ := unitDeriv U (1 / 2)
  refine ⟨l, hl_pos, μ, fun τ hτ ↦ ?_⟩
  let r := derivInv U τ; have hr_Ioc : r ∈ Ioc 0 1 := derivInv_mem_Ioc hU hτ
  suffices hlog : l * Real.log r + μ ≤ unitDeriv U r by
    rw [unitDeriv_derivInv hU hτ] at hlog
    have hlog' : Real.log r ≤ l⁻¹ * (τ - μ) := by rw [inv_mul_eq_div, le_div_iff₀' hl_pos]; linarith
    exact (Real.exp_log hr_Ioc.1).symm.trans_le (Real.exp_le_exp.mpr hlog')
  rcases le_or_gt (1 / 2) r with hr_ge | hr_lt
  · have hmul_nonpos :=
      mul_nonpos_of_nonneg_of_nonpos hl_pos.le (Real.log_nonpos hr_Ioc.1.le hr_Ioc.2)
    have hmono := hU.isBregmanGen.strictMonoOn_unitDeriv.monotoneOn
      ⟨by norm_num, by norm_num⟩ hr_Ioc hr_ge
    linarith
  · let Φ : ℝ → ℝ := fun x ↦ deriv U x - l * Real.log x
    have hsub : Icc r (1 / 2) ⊆ Ioo 0 1 := fun x hx ↦
      ⟨lt_of_lt_of_le hr_Ioc.1 hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have hd1 : ContinuousOn (deriv U) (Ioo 0 1) := by
      simpa [iteratedDeriv_one] using continuousOn_iteratedDeriv_Ioo hU.2.2.1 (by omega : 1 ≤ 2)
    have hΦ_cont : ContinuousOn Φ (Icc r (1 / 2)) := (hd1.mono hsub).sub (continuousOn_const.mul
      (ContinuousOn.log (continuousOn_id' (Icc r (1 / 2))) fun x hx ↦ (hsub hx).1.ne'))
    have hΦ_le := antitoneOn_of_hasDerivAt_nonpos (convex_Icc r (1 / 2)) hΦ_cont
      (f' := fun x ↦ iteratedDeriv 2 U x - l * x⁻¹)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hx_Ioo := hsub ⟨hx.1.le, hx.2.le⟩
        exact (hasDerivAt_deriv_Ioo hU.2.2.1 hx_Ioo).fun_sub
          ((Real.hasDerivAt_log hx_Ioo.1.ne').const_mul l))
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hx_Ioo := hsub ⟨hx.1.le, hx.2.le⟩
        have hle : iteratedDeriv 2 U x ≤ l * x⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀' hx_Ioo.1]; exact hU.2.2.2.2.2 hx_Ioo hhalf_Ioo hx.2.le
        linarith)
      ⟨le_rfl, hr_lt.le⟩ ⟨hr_lt.le, le_rfl⟩ hr_lt.le
    have hdr := unitDeriv_eq_deriv_of_mem_Ioo (U := U) ⟨hr_Ioc.1, hr_lt.trans (by norm_num)⟩
    have hdhalf : μ = deriv U (1 / 2) := unitDeriv_eq_deriv_of_mem_Ioo hhalf_Ioo
    have hmul_half := mul_nonpos_of_nonneg_of_nonpos hl_pos.le
      (Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    simp only [Φ] at hΦ_le; linarith

/-- Affine transformation $U_{l, \mu_0, \mu_1}(r) := l U(r) + \mu_1 r + \mu_0$. -/
@[expose] def affineGen (U : ℝ → ℝ) (l μ₀ μ₁ r : ℝ) : ℝ := l * U r + μ₁ * r + μ₀

/-- Unfolding equation for `affineGen`. -/
theorem affineGen_def (U : ℝ → ℝ) (l μ₀ μ₁ r : ℝ) :
    affineGen U l μ₀ μ₁ r = l * U r + μ₁ * r + μ₀ := rfl

/-- Derivative within $(0, 1]$ of `affineGen U l μ₀ μ₁` for $U \in C^1((0, 1])$. -/
theorem unitDeriv_affineGen {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioc 0 1)) (l μ₀ μ₁ : ℝ)
    {r : ℝ} (hr : r ∈ Ioc 0 1) : unitDeriv (affineGen U l μ₀ μ₁) r = l * unitDeriv U r + μ₁ := by
  have h1 := (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp hU).1 r
    hr).hasDerivWithinAt.const_mul l
  have h2 : HasDerivWithinAt (fun x ↦ μ₁ * x + μ₀) μ₁ (Ioc 0 1) r := by
    simpa using ((hasDerivWithinAt_id r (Ioc 0 1)).const_mul μ₁).add_const μ₀
  exact ((h1.fun_add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [affineGen, add_assoc])
    (by simp [affineGen, add_assoc])).derivWithin (uniqueDiffOn_Ioc 0 1 r hr)

/-- Second derivative of `affineGen U l μ₀ μ₁` on $(0, 1)$ for $U \in C^2((0, 1))$. -/
theorem iteratedDeriv_two_affineGen {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (l μ₀ μ₁ : ℝ)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    iteratedDeriv 2 (affineGen U l μ₀ μ₁) r = l * iteratedDeriv 2 U r := by
  have hd1_eq : deriv (affineGen U l μ₀ μ₁) =ᶠ[𝓝 r] fun x ↦ l * deriv U x + μ₁ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦
      ((((hasDerivAt_self_Ioo hU hx).const_mul l).fun_add
        (by simpa using ((hasDerivAt_id x).const_mul μ₁).add_const μ₀ :
          HasDerivAt (fun y ↦ μ₁ * y + μ₀) μ₁ x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [affineGen, add_assoc])).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd1_eq]
  simpa using (((hasDerivAt_deriv_Ioo hU hr).const_mul l).add_const μ₁).deriv

/-- Positive scaling and affine perturbation preserve `IsBregmanGen`. -/
theorem IsBregmanGen.affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) : IsBregmanGen (Papers.arxiv_2309_11666.affineGen U l μ₀ μ₁) :=
  ⟨((continuousOn_const.mul hU.1).add (continuousOn_const.mul continuousOn_id)).add
      continuousOn_const,
    strictConvexOn_linear_comb hU.2.1 hl μ₁ μ₀,
    ((contDiffOn_const.mul hU.2.2).add (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const⟩

/-- Positive scaling and affine perturbation preserve `IsRegularBregmanGen`. -/
theorem IsRegularBregmanGen.affineGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) : IsRegularBregmanGen (Papers.arxiv_2309_11666.affineGen U l μ₀ μ₁) := by
  have hB := hU.isBregmanGen.affineGen hl μ₀ μ₁
  refine ⟨hB.1, hB.2.2,
    ((contDiffOn_const.mul hU.2.2.1).add (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const,
    fun r hr ↦ ?_, ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [iteratedDeriv_two_affineGen hU.2.2.1 l μ₀ μ₁ hr]; exact mul_pos hl (hU.2.2.2.1 r hr)
  · have heq : unitDeriv (Papers.arxiv_2309_11666.affineGen U l μ₀ μ₁) =ᶠ[𝓝[>] 0]
        fun r ↦ l * unitDeriv U r + μ₁ :=
      Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hr ↦ unitDeriv_affineGen hU.2.1 l μ₀ μ₁ hr
    rw [tendsto_congr' heq]; exact (hU.2.2.2.2.1.const_mul_atBot hl).atBot_add tendsto_const_nhds
  · dsimp only; rw [iteratedDeriv_two_affineGen hU.2.2.1 l μ₀ μ₁ ha,
      iteratedDeriv_two_affineGen hU.2.2.1 l μ₀ μ₁ hb]
    linarith [mul_le_mul_of_nonneg_left (hU.2.2.2.2.2 ha hb hab) hl.le]

/-- Real scalar Bregman divergence scales homogenously under `affineGen` for $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) (l μ₀ μ₁ r : ℝ)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal (affineGen U l μ₀ μ₁) r r₀ = l * scalarBregmanReal U r r₀ := by
  rw [scalarBregmanReal, scalarBregmanReal, unitDeriv_affineGen hU.2.2 l μ₀ μ₁ hr₀,
    affineGen, affineGen]; ring

/-- Extended scalar Bregman divergence scales homogenously under `affineGen` for $l > 0$ and
$r_0 \in [0, 1]$. -/
theorem scalarBregman_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ r : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 1) :
    scalarBregman (affineGen U l μ₀ μ₁) r r₀ = ENNReal.ofReal l * scalarBregman U r r₀ := by
  by_cases hr₀_pos : 0 < r₀
  · rw [scalarBregman_of_pos hr₀_pos, scalarBregman_of_pos hr₀_pos,
      scalarBregmanReal_affineGen hU l μ₀ μ₁ r ⟨hr₀_pos, hr₀.2⟩, ENNReal.ofReal_mul hl.le]
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp [scalarBregman, hr₀_pos]
    · have heq : unitDeriv (affineGen U l μ₀ μ₁) =ᶠ[𝓝[>] 0]
          fun h ↦ l * unitDeriv U h + μ₁ :=
        Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ hh ↦
          unitDeriv_affineGen hU.2.2 l μ₀ μ₁ hh
      have hbot_iff : unitDerivZero (affineGen U l μ₀ μ₁) = ⊥ ↔ unitDerivZero U = ⊥ := by
        rw [unitDerivZero_eq_bot_iff (hU.affineGen hl μ₀ μ₁), unitDerivZero_eq_bot_iff hU,
          tendsto_congr' heq]
        refine ⟨fun ht ↦ ?_, fun ht ↦ (ht.const_mul_atBot hl).atBot_add tendsto_const_nhds⟩
        exact ((ht.atBot_add (tendsto_const_nhds (x := -μ₁))).const_mul_atBot
          (inv_pos.mpr hl)).congr fun _ ↦ by field_simp [hl.ne']; ring
      by_cases hbot : unitDerivZero U = ⊥
      · simp [scalarBregman, hr₀_pos, hr0, hbot, hbot_iff.mpr hbot,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl).ne']
      · have hbot' : unitDerivZero (affineGen U l μ₀ μ₁) ≠ ⊥ := mt hbot_iff.mp hbot
        have hlim2 := (tendsto_congr' heq).mpr
          (((tendsto_unitDeriv_nhdsGT_zero_real hU hbot).const_mul l).add_const μ₁)
        have htoReal := tendsto_nhds_unique
          (tendsto_unitDeriv_nhdsGT_zero_real (hU.affineGen hl μ₀ μ₁) hbot') hlim2
        simp only [scalarBregman, hr₀_pos, ↓reduceIte, hr0, hbot, hbot', htoReal,
          ← ENNReal.ofReal_mul hl.le]
        congr 1; simp only [affineGen]; ring

/-- Invariance of `concavityIndex` under `affineGen` with $l > 0$ on $(0, 1)$. -/
theorem concavityIndex_affineGen {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {l : ℝ}
    (hl : 0 < l) (μ₀ μ₁ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    concavityIndex (affineGen U l μ₀ μ₁) r = concavityIndex U r := by
  have heq : (fun h ↦ (((1 / iteratedDeriv 2 (affineGen U l μ₀ μ₁) (r + h) -
        1 / iteratedDeriv 2 (affineGen U l μ₀ μ₁) r) / h : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
      fun h ↦ ((l⁻¹ * ((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h) : ℝ) :
        EReal) :=
    Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2)) fun h hh ↦ by
      dsimp only
      rw [iteratedDeriv_two_affineGen hU l μ₀ μ₁ ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩,
        iteratedDeriv_two_affineGen hU l μ₀ μ₁ hr]
      congr 1; field_simp [hl.ne']
  rw [concavityIndex, limsup_congr heq, iteratedDeriv_two_affineGen hU l μ₀ μ₁ hr,
    ← EReal.coe_mul, EReal.limsup_const_mul_of_pos (inv_pos.mpr hl), ← mul_assoc, ← EReal.coe_mul,
    show r * (l * iteratedDeriv 2 U r) * l⁻¹ = r * iteratedDeriv 2 U r by field_simp [hl.ne'],
    concavityIndex, ← EReal.coe_mul]

/-- Transformation rule for `derivInv` under `affineGen` with $l > 0$. -/
theorem derivInv_affineGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) {τ : ℝ} (hτ : τ ≤ l * unitDeriv U 1 + μ₁) :
    derivInv (affineGen U l μ₀ μ₁) τ = derivInv U (l⁻¹ * (τ - μ₁)) := by
  have hτ' : l⁻¹ * (τ - μ₁) ≤ unitDeriv U 1 := by rw [inv_mul_eq_div, div_le_iff₀' hl]; linarith
  have hr := derivInv_mem_Ioc hU hτ'
  have heq : unitDeriv (affineGen U l μ₀ μ₁) (derivInv U (l⁻¹ * (τ - μ₁))) = τ := by
    rw [unitDeriv_affineGen hU.2.1 l μ₀ μ₁ hr, unitDeriv_derivInv hU hτ']; field_simp [hl.ne']; ring
  calc derivInv (affineGen U l μ₀ μ₁) τ
      = derivInv (affineGen U l μ₀ μ₁)
          (unitDeriv (affineGen U l μ₀ μ₁) (derivInv U (l⁻¹ * (τ - μ₁)))) := by rw [heq]
    _ = derivInv U (l⁻¹ * (τ - μ₁)) := derivInv_unitDeriv (hU.affineGen hl μ₀ μ₁) hr

/-- Scaling rule for `radiusParamScalar` under `affineGen` with $l > 0$:
`radiusParamScalar (affineGen U l μ₀ μ₁) (l * D) = radiusParamScalar U D`. -/
theorem radiusParamScalar_affineGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    radiusParamScalar (affineGen U l μ₀ μ₁) (l * D) = radiusParamScalar U D := by
  let R := radiusParamScalar U D; have hR := radiusParamScalar_mem_Ico hU hD
  refine radiusParamScalar_eq (hU.affineGen hl μ₀ μ₁) hR ?_
  rw [unitDeriv_affineGen hU.2.1 l μ₀ μ₁ ⟨by linarith [hR.1], hR.2.le⟩,
    unitDeriv_affineGen hU.2.1 l μ₀ μ₁ ⟨by linarith [hR.2], by linarith [hR.1]⟩]
  rw [show l * unitDeriv U R + μ₁ - (l * unitDeriv U (1 - R) + μ₁) =
      l * (unitDeriv U R - unitDeriv U (1 - R)) by ring, radiusParamScalar_spec hU hD]

/-- Transformation rule for `curvatureBoundScalar` under `affineGen` with $l > 0$ and
$R \in (0, 1)$. -/
theorem curvatureBoundScalar_affineGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l : ℝ}
    (hl : 0 < l) (μ₀ μ₁ : ℝ) {R : ℝ} (hR : R ∈ Ioo 0 1) :
    curvatureBoundScalar (affineGen U l μ₀ μ₁) R = l * curvatureBoundScalar U R + μ₁ := by
  let ψ := fun r ↦ unitDeriv U (1 - r) + r * iteratedDeriv 2 U r
  have himg : (fun r ↦ unitDeriv (affineGen U l μ₀ μ₁) (1 - r) +
        r * iteratedDeriv 2 (affineGen U l μ₀ μ₁) r) '' Ioc 0 R =
      (fun x ↦ l * x + μ₁) '' (ψ '' Ioc 0 R) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
    rw [unitDeriv_affineGen hU.2.1 l μ₀ μ₁ ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩,
      iteratedDeriv_two_affineGen hU.2.2.1 l μ₀ μ₁ ⟨hr.1, hr.2.trans_lt hR.2⟩]
    simp only [ψ]; ring_nf
  rw [curvatureBoundScalar, himg]
  have hne : (ψ '' Ioc 0 R).Nonempty := ⟨ψ R, mem_image_of_mem _ ⟨hR.1, le_rfl⟩⟩
  have hbdd := bddAbove_curvatureBoundScalar_image hU hR
  have hbdd' : BddAbove ((fun x ↦ l * x + μ₁) '' (ψ '' Ioc 0 R)) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨l * M + μ₁, by rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hM hx) hl.le]⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx_le : x ≤ curvatureBoundScalar U R := le_csSup hbdd hx
    linarith [mul_le_mul_of_nonneg_left hx_le hl.le]
  · have hle : curvatureBoundScalar U R ≤
        l⁻¹ * (sSup ((fun x ↦ l * x + μ₁) '' (ψ '' Ioc 0 R)) - μ₁) := by
      refine csSup_le hne fun x hx ↦ ?_
      have hx' := le_csSup hbdd' (mem_image_of_mem (fun y ↦ l * y + μ₁) hx)
      rw [inv_mul_eq_div, le_div_iff₀' hl]; linarith
    rw [inv_mul_eq_div, le_div_iff₀' hl] at hle; linarith

/-- Any function $U : \mathbb{R} \to \mathbb{R}$ admits a unit-scale affine shift
`affineGen U 1 (-U 0) (U 0 - U 1)` vanishing at both $0$ and $1$. -/
theorem exists_zero_one_normalized_affineGen (U : ℝ → ℝ) :
    affineGen U 1 (-U 0) (U 0 - U 1) 0 = 0 ∧ affineGen U 1 (-U 0) (U 0 - U 1) 1 = 0 := by
  simp [affineGen]

private lemma IsBregmanGen.neg_of_mem_Ioo {U : ℝ → ℝ} (hB : IsBregmanGen U) (h0 : U 0 = 0)
    (h1 : U 1 = 0) {u : ℝ} (hu : u ∈ Ioo 0 1) : U u < 0 := by
  simpa [h0, h1] using hB.2.1.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
    (sub_pos.mpr hu.2) hu.1 (by ring)

private lemma continuousOn_genSlice {U : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 1)) (D : Set ℝ)
    (hsub : D ⊆ Icc 0 1) (a b c d p q : ℝ) (hpq : ∀ z ∈ D, p * z + q ∈ Icc 0 1) :
    ContinuousOn (fun z ↦ a * U z + b * z + c - d * U (p * z + q)) D :=
  (((continuousOn_const.mul (hU.mono hsub)).add (continuousOn_const.mul continuousOn_id)).add
    continuousOn_const).sub
    (continuousOn_const.mul (hU.comp ((continuousOn_const.mul continuousOn_id).add
      continuousOn_const) hpq))

private lemma hasDerivAt_deriv_comp_affine {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (a b x : ℝ) (haxb : a * x + b ∈ Ioo 0 1) :
    HasDerivAt (fun z ↦ deriv U (a * z + b)) (a * iteratedDeriv 2 U (a * x + b)) x := by
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_deriv_Ioo hU haxb).comp x
    (by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
      HasDerivAt (fun z ↦ a * z + b) a x)

private lemma hasDerivAt_genSlice {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (a b c d p q x : ℝ) (hx : x ∈ Ioo 0 1) (hpxq : p * x + q ∈ Ioo 0 1) :
    HasDerivAt (fun z ↦ a * U z + b * z + c - d * U (p * z + q))
      (a * deriv U x + b - d * (p * deriv U (p * x + q))) x := by
  have h1 := (hasDerivAt_self_Ioo hU hx).const_mul a
  have h2 : HasDerivAt (fun z ↦ b * z + c) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).add_const c
  have h3 : HasDerivAt (fun z ↦ d * U (p * z + q)) (d * (p * deriv U (p * x + q))) x := by
    simpa [Function.comp_def, mul_comm] using ((hasDerivAt_self_Ioo hU hpxq).comp x
      (by simpa using ((hasDerivAt_id x).const_mul p).add_const q :
        HasDerivAt (fun z ↦ p * z + q) p x)).const_mul d
  exact ((h1.fun_add h2).fun_sub h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)

private lemma convexOn_genSlice {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l r : ℝ}
    (hsub : Icc l r ⊆ Icc 0 1) (a b c p q : ℝ)
    (hpq_Icc : ∀ z ∈ Icc l r, p * z + q ∈ Icc 0 1)
    (hpq_Ioo : ∀ z ∈ Ioo l r, z ∈ Ioo 0 1 ∧ p * z + q ∈ Ioo 0 1)
    (hd2 : ∀ z ∈ Ioo l r, 0 ≤ a * iteratedDeriv 2 U z - p * (p * iteratedDeriv 2 U (p * z + q))) :
    ConvexOn ℝ (Icc l r) (fun z ↦ a * U z + b * z + c - 1 * U (p * z + q)) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc l r)
    (continuousOn_genSlice hU.1 (Icc l r) hsub a b c 1 p q hpq_Icc)
    (f' := fun z ↦ a * deriv U z + b - 1 * (p * deriv U (p * z + q)))
    (f'' := fun z ↦ a * iteratedDeriv 2 U z - p * (p * iteratedDeriv 2 U (p * z + q)))
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact (hasDerivAt_genSlice hU.2.2.1 a b c 1 p q z
        (hpq_Ioo z hz).1 (hpq_Ioo z hz).2).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      have hd_a := ((hasDerivAt_deriv_Ioo hU.2.2.1 (hpq_Ioo z hz).1).const_mul a).add_const b
      have hd_b := (hasDerivAt_deriv_comp_affine hU.2.2.1 p q z (hpq_Ioo z hz).2).const_mul p
      exact ((hd_a.fun_sub hd_b).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring)).hasDerivWithinAt)
    fun z hz ↦ by rw [interior_Icc] at hz; exact hd2 z hz

private lemma antitoneOn_genSlice {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l r : ℝ}
    (hsub : Icc l r ⊆ Icc 0 1) (a b c p q : ℝ)
    (hpq_Icc : ∀ z ∈ Icc l r, p * z + q ∈ Icc 0 1)
    (hpq_Ioo : ∀ z ∈ Ioo l r, z ∈ Ioo 0 1 ∧ p * z + q ∈ Ioo 0 1)
    (hd1 : ∀ z ∈ Ioo l r, a * deriv U z + b - 1 * (p * deriv U (p * z + q)) ≤ 0) :
    AntitoneOn (fun z ↦ a * U z + b * z + c - 1 * U (p * z + q)) (Icc l r) :=
  antitoneOn_of_hasDerivAt_nonpos (convex_Icc l r)
    (continuousOn_genSlice hU.1 (Icc l r) hsub a b c 1 p q hpq_Icc)
    (f' := fun z ↦ a * deriv U z + b - 1 * (p * deriv U (p * z + q)))
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact hasDerivAt_genSlice hU.2.2.1 a b c 1 p q z (hpq_Ioo z hz).1 (hpq_Ioo z hz).2)
    fun z hz ↦ by rw [interior_Icc] at hz; exact hd1 z hz

/-- Four-term convex combination lower bound for a regular Bregman generator $U$ normalized by
$U(0) = U(1) = 0$: for all $r, s, t \in [0, 1]$,
$(1 - t) U(r) + t U(s) + r U(1 - t) + s U(t) \le U((1 - t) r + t s)$. -/
theorem gen_convex_comb_ge {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) (h0 : U 0 = 0)
    (h1 : U 1 = 0) {r s t : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (1 - t) * U r + t * U s + r * U (1 - t) + s * U t ≤ U ((1 - t) * r + t * s) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [h0, h1]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [h0, h1]
  have hUt_neg : U t < 0 := hU.isBregmanGen.neg_of_mem_Ioo h0 h1 ⟨ht0, ht1⟩
  have hU1t_neg : U (1 - t) < 0 :=
    hU.isBregmanGen.neg_of_mem_Ioo h0 h1 ⟨sub_pos.mpr ht1, by linarith⟩
  let G : ℝ → ℝ → ℝ := fun x y ↦
    (1 - t) * U x + t * U y + x * U (1 - t) + y * U t - U ((1 - t) * x + t * y)
  suffices hG : G r s ≤ 0 by simp only [G] at hG; linarith
  have hG0 : ∀ y ∈ Icc 0 1, G 0 y ≤ 0 := fun y hy ↦ by
    have hconv : ConvexOn ℝ (Icc 0 1) (fun y ↦ G 0 y) :=
      (convexOn_genSlice hU Subset.rfl t (U t) ((1 - t) * U 0) t 0
        (fun y hy ↦ ⟨by nlinarith [hy.1, ht0], by nlinarith [hy.2, ht1]⟩)
        (fun y hy ↦ ⟨hy, by nlinarith [hy.1, ht0], by nlinarith [hy.2, ht1]⟩) fun y hy ↦ by
          simp only [add_zero]
          have hm := hU.2.2.2.2.2 ⟨mul_pos ht0 hy.1, by nlinarith [hy.2, ht1]⟩ hy
            (by nlinarith [hy.1, ht1])
          have hnn : 0 ≤ y * (t * iteratedDeriv 2 U y - t * (t * iteratedDeriv 2 U (t * y))) := by
            rw [show y * (t * iteratedDeriv 2 U y - t * (t * iteratedDeriv 2 U (t * y))) =
                t * (y * iteratedDeriv 2 U y - (t * y) * iteratedDeriv 2 U (t * y)) by ring]
            exact mul_nonneg ht0.le (sub_nonneg.mpr hm)
          exact nonneg_of_mul_nonneg_right hnn hy.1).congr fun _ _ ↦ by simp only [G]; ring_nf
    simpa [G, h0, h1] using hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  have hG1 : ∀ y ∈ Icc 0 1, G 1 y ≤ 0 := fun y hy ↦ by
    have hanti : AntitoneOn (fun y ↦ G 1 y) (Icc 0 1) :=
      (antitoneOn_genSlice hU Subset.rfl t (U t) ((1 - t) * U 1 + U (1 - t)) t (1 - t)
        (fun y hy ↦ ⟨by nlinarith [hy.1, ht0, ht1], by nlinarith [hy.2, ht0]⟩)
        (fun y hy ↦ ⟨hy, by nlinarith [hy.1, ht0, ht1], by nlinarith [hy.2, ht0]⟩) fun y hy ↦ by
          have hty : t * y + (1 - t) ∈ Ioo 0 1 :=
            ⟨by nlinarith [hy.1, ht0, ht1], by nlinarith [hy.2, ht0]⟩
          have hd_lt : deriv U y < deriv U (t * y + (1 - t)) := by
            rw [← unitDeriv_eq_deriv_of_mem_Ioo hy, ← unitDeriv_eq_deriv_of_mem_Ioo hty]
            exact hU.isBregmanGen.strictMonoOn_unitDeriv ⟨hy.1, hy.2.le⟩ ⟨hty.1, hty.2.le⟩
              (by nlinarith [hy.2, ht1])
          nlinarith [hUt_neg, ht0]).congr fun _ _ ↦ by simp only [G]; ring_nf
    exact (hanti ⟨le_rfl, zero_le_one⟩ hy hy.1).trans_eq (by simp [G, h0, h1])
  have hGs_le0 : ∀ x ∈ Icc 0 s, G x s ≤ 0 := fun x hx ↦ by
    have hanti : AntitoneOn (fun z ↦ G z s) (Icc 0 s) :=
      (antitoneOn_genSlice hU (fun z hz ↦ ⟨hz.1, hz.2.trans hs.2⟩) (1 - t) (U (1 - t))
        (t * U s + s * U t) (1 - t) (t * s)
        (fun z hz ↦ ⟨by nlinarith [hz.1, hs.1, ht0, ht1], by nlinarith [hz.2, hs.2, ht0, ht1]⟩)
        (fun z hz ↦ ⟨⟨hz.1, hz.2.trans_le hs.2⟩,
          by nlinarith [hz.1, hs.1, ht0, ht1], by nlinarith [hz.2, hs.2, ht0, ht1]⟩) fun z hz ↦ by
          have hz_Ioo : z ∈ Ioo 0 1 := ⟨hz.1, hz.2.trans_le hs.2⟩
          have hcomb_Ioo : (1 - t) * z + t * s ∈ Ioo 0 1 :=
            ⟨by nlinarith [hz.1, hs.1, ht0, ht1], by nlinarith [hz.2, hs.2, ht0, ht1]⟩
          have hd_le : deriv U z ≤ deriv U ((1 - t) * z + t * s) := by
            rw [← unitDeriv_eq_deriv_of_mem_Ioo hz_Ioo, ← unitDeriv_eq_deriv_of_mem_Ioo hcomb_Ioo]
            exact hU.isBregmanGen.strictMonoOn_unitDeriv.monotoneOn ⟨hz_Ioo.1, hz_Ioo.2.le⟩
              ⟨hcomb_Ioo.1, hcomb_Ioo.2.le⟩ (by nlinarith [hz.2, ht0])
          nlinarith [hU1t_neg, ht1]).congr fun _ _ ↦ by simp only [G]; ring_nf
    exact (hanti ⟨le_rfl, hs.1⟩ hx hx.1).trans (hG0 s hs)
  rcases le_or_gt r s with hrs | hsr
  · exact hGs_le0 r ⟨hr.1, hrs⟩
  · have hs_lt1 : s < 1 := hsr.trans_le hr.2
    have hconv : ConvexOn ℝ (Icc s 1) (fun z ↦ G z s) :=
      (convexOn_genSlice hU (fun z hz ↦ ⟨hs.1.trans hz.1, hz.2⟩) (1 - t) (U (1 - t))
        (t * U s + s * U t) (1 - t) (t * s)
        (fun z hz ↦ ⟨by nlinarith [hz.1, hs.1, ht0, ht1], by nlinarith [hz.2, hs.2, ht0, ht1]⟩)
        (fun z hz ↦ ⟨⟨lt_of_le_of_lt hs.1 hz.1, hz.2⟩,
          by nlinarith [hz.1, hs.1, ht0, ht1], by nlinarith [hz.1, hz.2, ht0, ht1]⟩) fun z hz ↦ by
          have hz_Ioo : z ∈ Ioo 0 1 := ⟨lt_of_le_of_lt hs.1 hz.1, hz.2⟩
          let u := (1 - t) * z + t * s
          have hu_Ioo : u ∈ Ioo 0 1 :=
            ⟨by nlinarith [hz_Ioo.1, hs.1, ht0, ht1], by nlinarith [hz.1, hz.2, ht0, ht1]⟩
          have hle1 : ((1 - t) * z) * iteratedDeriv 2 U u ≤ u * iteratedDeriv 2 U u :=
            mul_le_mul_of_nonneg_right (by dsimp only [u]; nlinarith [hs.1, ht0])
              (hU.2.2.2.1 u hu_Ioo).le
          have hle2 : ((1 - t) * z) * iteratedDeriv 2 U u ≤ z * iteratedDeriv 2 U z :=
            hle1.trans (hU.2.2.2.2.2 hu_Ioo hz_Ioo (by dsimp only [u]; nlinarith [hz.1, ht0]))
          have hnn : 0 ≤ z * ((1 - t) * iteratedDeriv 2 U z -
              (1 - t) * ((1 - t) * iteratedDeriv 2 U u)) := by
            rw [show z * ((1 - t) * iteratedDeriv 2 U z -
                  (1 - t) * ((1 - t) * iteratedDeriv 2 U u)) =
                (1 - t) * (z * iteratedDeriv 2 U z - ((1 - t) * z) * iteratedDeriv 2 U u) by ring]
            exact mul_nonneg (sub_pos.mpr ht1).le (sub_nonneg.mpr hle2)
          exact nonneg_of_mul_nonneg_right hnn hz_Ioo.1).congr fun _ _ ↦ by simp only [G]; ring_nf
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
    have hineq := hconv.2 ⟨le_rfl, hs_lt1.le⟩ ⟨hs_lt1.le, le_rfl⟩
      (div_nonneg (sub_nonneg.mpr hr.2) h1s_pos.le) (div_nonneg (sub_nonneg.mpr hsr.le) h1s_pos.le)
      (by field_simp [h1s_pos.ne']; ring)
    simp only [smul_eq_mul] at hineq
    rw [show (1 - r) / (1 - s) * s + (r - s) / (1 - s) * 1 = r by
      field_simp [h1s_pos.ne']; ring] at hineq
    nlinarith [hGs_le0 s ⟨hs.1, le_rfl⟩, hG1 s hs,
      div_nonneg (sub_nonneg.mpr hr.2) h1s_pos.le, div_nonneg (sub_nonneg.mpr hsr.le) h1s_pos.le]

/-- Four-term convex combination lower bound for `scalarBregmanReal` associated with a regular
Bregman generator $U$ satisfying $U(0) = U(1) = 0$. -/
theorem scalarBregmanReal_convex_comb_ge {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) (h0 : U 0 = 0)
    (h1 : U 1 = 0) {r s t : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (r₀ : ℝ) :
    (1 - t) * scalarBregmanReal U r r₀ + t * scalarBregmanReal U s r₀ +
      r * U (1 - t) + s * U t ≤ scalarBregmanReal U ((1 - t) * r + t * s) r₀ := by
  have hgen := gen_convex_comb_ge hU h0 h1 hr hs ht; simp only [scalarBregmanReal]; linarith

/-- Strict monotonicity of $r \mapsto D r - U(r) - U(1 - r)$ on $[0, R]$ when $R \in (1/2, 1)$
satisfies $U'(R) - U'(1 - R) = D$. -/
theorem strictMonoOn_linear_sub_symm_gen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {D R : ℝ}
    (hR : R ∈ Ioo (1 / 2 : ℝ) 1) (hRD : unitDeriv U R - unitDeriv U (1 - R) = D) :
    StrictMonoOn (fun r ↦ D * r - U r - U (1 - r)) (Icc 0 R) := by
  have hR_pos : 0 < R := by linarith [hR.1]
  have hcont : ContinuousOn (fun r ↦ D * r - U r - U (1 - r)) (Icc 0 R) :=
    (continuousOn_genSlice hU.1 (Icc 0 R) (fun r hr ↦ ⟨hr.1, hr.2.trans hR.2.le⟩) (-1) D 0 1 (-1) 1
      fun r hr ↦ ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩).congr fun _ _ ↦ by ring_nf
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) hcont fun r hr ↦ ?_
  rw [interior_Icc] at hr
  have hr_Ioo : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans hR.2⟩
  have h1r_Ioo : (-1) * r + 1 ∈ Ioo 0 1 := ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩
  have h1r_Ioo' : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩
  have hd : HasDerivAt (fun x ↦ D * x - U x - U (1 - x))
      ((-1) * deriv U r + D - 1 * ((-1) * deriv U ((-1) * r + 1))) r :=
    (hasDerivAt_genSlice hU.2.2.1 (-1) D 0 1 (-1) 1 r hr_Ioo h1r_Ioo).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring_nf)
  rw [hd.deriv, show (-1 : ℝ) * r + 1 = 1 - r by ring, ← unitDeriv_eq_deriv_of_mem_Ioo hr_Ioo,
    ← unitDeriv_eq_deriv_of_mem_Ioo h1r_Ioo']
  have h1R_Ioc : 1 - R ∈ Ioc 0 1 := ⟨by linarith [hR.2], by linarith [hR_pos]⟩
  have hlt1 := hU.isBregmanGen.strictMonoOn_unitDeriv ⟨hr_Ioo.1, hr_Ioo.2.le⟩ ⟨hR_pos, hR.2.le⟩ hr.2
  have hlt2 := hU.isBregmanGen.strictMonoOn_unitDeriv h1R_Ioc ⟨h1r_Ioo'.1, h1r_Ioo'.2.le⟩
    (by linarith [hr.2])
  linarith

/-- Upper bound $-U(r) - U(1 - r) \le -r U'(r) + r \nu_U(R)$ for $r \in (0, R]$ when $U$ is a
regular Bregman generator with $U(0) = U(1) = 0$ and $R \in (0, 1)$. -/
theorem neg_symm_gen_le_curvatureBoundScalar {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    (h0 : U 0 = 0) (h1 : U 1 = 0) {R : ℝ} (hR : R ∈ Ioo 0 1) :
    ∀ r ∈ Ioc 0 R, -U r - U (1 - r) ≤ -r * unitDeriv U r + r * curvatureBoundScalar U R := by
  let ν := curvatureBoundScalar U R
  let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else U r + U (1 - r) - r * unitDeriv U r + r * ν
  have hF0 : F 0 = 0 := by simp [F]
  have hF_cont : ContinuousOn F (Icc 0 R) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [ContinuousWithinAt, hF0, nhdsWithin_Icc_eq_nhdsGE hR.1, ← insert_Ioi, nhdsWithin_insert,
        tendsto_sup]
      refine ⟨(tendsto_pure_nhds F 0).trans (by rw [hF0]), ?_⟩
      have hsub1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] 0) (𝓝[Icc 0 1] 1) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
          Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hr ↦
            ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
      have hlim := (((h0 ▸ hU.isBregmanGen.tendsto_nhdsGT_zero).add (by
        simpa [Function.comp_def, h1] using (hU.1 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hsub1)).sub
        (tendsto_mul_unitDeriv_nhdsGT_zero hU.isBregmanGen)).add (by
        simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const ν : Tendsto (fun r : ℝ ↦ r * ν) (𝓝[>] 0) (𝓝 0))
      exact ((by simpa using hlim : Tendsto
        (fun r ↦ U r + U (1 - r) - r * unitDeriv U r + r * ν) (𝓝[>] 0) (𝓝 0)).congr'
        (Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by simp [F, hr.ne']))
    · have h12 : ContinuousWithinAt (fun r ↦ U r + U (1 - r) + r * ν) (Icc 0 R) x :=
        (continuousOn_genSlice hU.1 (Icc 0 R) (fun r hr ↦ ⟨hr.1, hr.2.trans hR.2.le⟩)
          1 ν 0 (-1) (-1) 1 (fun r hr ↦ ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩) x hx).congr
          (fun _ _ ↦ by ring_nf) (by ring_nf)
      have hcU := hU.isBregmanGen.continuousOn_unitDeriv x ⟨hx_pos, hx.2.trans hR.2.le⟩
      have h3 : ContinuousWithinAt (unitDeriv U) (Icc 0 R) x :=
        hcU.mono_of_mem_nhdsWithin (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos))) fun r ⟨hr1, hr2⟩ ↦ ⟨hr2, hr1.2.trans hR.2.le⟩)
      refine (ContinuousWithinAt.sub h12 (continuousWithinAt_id.mul h3)).congr_of_eventuallyEq
        (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos)) fun r (hr : 0 < r) ↦ by
          change F r = (U r + U (1 - r) + r * ν) - r * unitDeriv U r
          simp only [F, hr.ne', ↓reduceIte]; ring)
        (by change F x = (U x + U (1 - x) + x * ν) - x * unitDeriv U x
            simp only [F, hx_pos.ne', ↓reduceIte]; ring)
  have hF_deriv : ∀ r ∈ interior (Icc 0 R),
      HasDerivAt F (ν - (unitDeriv U (1 - r) + r * iteratedDeriv 2 U r)) r := fun r hr ↦ by
    rw [interior_Icc] at hr
    have hr_Ioo : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans hR.2⟩
    have h1r_Ioo : (-1) * r + 1 ∈ Ioo 0 1 := ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩
    have h1r_Ioo' : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2, hR.2], by linarith [hr.1]⟩
    have hd3 : HasDerivAt (fun z ↦ z * deriv U z) (1 * deriv U r + r * iteratedDeriv 2 U r) r :=
      (hasDerivAt_id r).fun_mul (hasDerivAt_deriv_Ioo hU.2.2.1 hr_Ioo)
    have heq : (fun z ↦ 1 * U z + ν * z + 0 - (-1) * U ((-1) * z + 1) - z * deriv U z) =ᶠ[𝓝 r]
        F :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr_Ioo) fun z hz ↦ by
        simp only [F, hz.1.ne', ↓reduceIte, unitDeriv_eq_deriv_of_mem_Ioo hz]; ring_nf
    have hd_raw := ((hasDerivAt_genSlice hU.2.2.1 1 ν 0 (-1) (-1) 1 r hr_Ioo h1r_Ioo).fun_sub
      hd3).congr_of_eventuallyEq heq.symm
    have hval : 1 * deriv U r + ν - (-1) * ((-1) * deriv U ((-1) * r + 1)) -
        (1 * deriv U r + r * iteratedDeriv 2 U r) =
        ν - (unitDeriv U (1 - r) + r * iteratedDeriv 2 U r) := by
      rw [show (-1 : ℝ) * r + 1 = 1 - r by ring, unitDeriv_eq_deriv_of_mem_Ioo h1r_Ioo']; ring
    rwa [hval] at hd_raw
  have hF_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 R) hF_cont
    (fun r hr ↦ (hF_deriv r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ by
      rw [(hF_deriv r hr).deriv]; rw [interior_Icc] at hr
      linarith [le_curvatureBoundScalar hU hR ⟨hr.1, hr.2.le⟩]
  intro r hr; have h0_le : F 0 ≤ F r := hF_mono ⟨le_rfl, hR.1.le⟩ ⟨hr.1.le, hr.2⟩ hr.1.le
  simp only [F, ↓reduceIte, hr.1.ne'] at h0_le; linarith

end Papers.arxiv_2309_11666
