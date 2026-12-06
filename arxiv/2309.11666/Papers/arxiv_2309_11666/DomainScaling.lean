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

public import Papers.arxiv_2309_11666.ErrorEstimate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Domain Scaling and Marginal Rescaling for Regularized Optimal Transport

This module formalizes under standard Lean axioms the domain-scaled Bregman generators $W_b^a$
on $[0, a]$, preservation of regularity and normalization under domain scaling, simultaneous
marginal and domain scaling invariance of the regularized optimal transport problem and its error
estimate, and the mismatched-scaling reduction of Morikuni, Sakakibara, and Takatsu
(`arXiv:2309.11666`).

## Main declarations

* `Papers.arxiv_2309_11666.domainScaledGen`,
  `Papers.arxiv_2309_11666.IsRegularBregmanGenOn`,
  `Papers.arxiv_2309_11666.isRegularBregmanGenOn_domainScaledGen`: domain-rescaled generator
  $W_b^a(r) = a b^{-1} W(a^{-1} b r)$ on $[0, a]$, regularity on $[0, b]$, and preservation of
  regularity and normalization.
* `Papers.arxiv_2309_11666.scalarBregmanOnReal`,
  `Papers.arxiv_2309_11666.planBregmanOnReal`,
  `Papers.arxiv_2309_11666.regObjectiveOn`,
  `Papers.arxiv_2309_11666.existsUnique_isMinOn_regObjectiveOn_domainScaledGen`: Bregman
  divergences and regularized transport problem on $\Pi(a x, a y)$ with exact scaling covariance.
* `Papers.arxiv_2309_11666.bregmanRadiusOn`, `Papers.arxiv_2309_11666.radiusParamOn`,
  `Papers.arxiv_2309_11666.curvatureBoundOn`, `Papers.arxiv_2309_11666.derivInvOn`, and
  `Papers.arxiv_2309_11666.regTransport_error_le_domainScaledGen`: scaling-invariant error
  estimate on $\Pi(a x, a y)$.
* `Papers.arxiv_2309_11666.regObjectiveOn_mismatched_smul`,
  `Papers.arxiv_2309_11666.existsUnique_isMinOn_regObjectiveOn_mismatched`,
  `Papers.arxiv_2309_11666.regPlan_mismatched_not_mem_transportPlans_of_ne_one`, and
  `Papers.arxiv_2309_11666.prodPlan_inv_smul_not_le_one`: mismatched-scaling reduction on
  $\Pi(\widetilde{a} x, \widetilde{a} y)$ with $W_b^a$ ($\widetilde{a} \le a$), and formalization
  of two source notation discrepancies in Section 4.

## Source correspondence

* Section 4, Subsection 4.2 (Scaling, `main.tex` lines 1101–1336): domain scaling $W_b^a$,
  regularity preservation, objective and minimizer scaling, and error estimate scaling.
* Section 4, Subsection 4.3 (Data scaling, `main.tex` lines 1338–1366): mismatched scaling
  reduction to $W_b^{a / \widetilde{a}}$ on $\Pi(x, y)$.

## Formalization notes

* Section 4, Subsection 4.2 (`arXiv:2309.11666`, `main.tex` line 1220) writes
  $D_U(\widetilde{\Pi}, a^{-1} x \otimes y)$ inside the unit-simplex problem over $\Pi(x, y)$.
  The correct second argument is $x \otimes y$
  (`existsUnique_isMinOn_regObjectiveOn_domainScaledGen`), whereas $a^{-1} (x \otimes y)$ fails
  to lie in $\Pi(x, y)$ whenever $a \ne 1$ and exceeds $1$ when $0 < a < 1$
  (`prodPlan_inv_smul_not_le_one`).
* Section 4, Subsection 4.3 (`arXiv:2309.11666`, `main.tex` lines 1359–1360) omits the outer
  prefactor $\widetilde{a} \cdot$ on the right-hand side of the $\mathrm{argmin}$ equality
  over $\Pi(x, y)$. The unique minimizer on $\Pi(\widetilde{a} x, \widetilde{a} y)$ is
  $\widetilde{a} \Pi^{W_b^{a / \widetilde{a}}}(C, x, y, \varepsilon)$
  (`existsUnique_isMinOn_regObjectiveOn_mismatched`), while
  $\Pi^{W_b^{a / \widetilde{a}}}(C, x, y, \varepsilon) \notin \Pi(\widetilde{a} x, \widetilde{a} y)$
  whenever $\widetilde{a} \ne 1$ (`regPlan_mismatched_not_mem_transportPlans_of_ne_one`).
-/

public section

open Filter Function Set
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Domain-Scaled Generators $W_b^a$ and Regularity Preservation -/

/-- Domain-rescaled generator $W_b^a(r) := a b^{-1} W(a^{-1} b r)$ mapping $[0, a]$ to $a b^{-1}$
times the values of $W$ on $[0, b]$. -/
@[expose] noncomputable def domainScaledGen (W : ℝ → ℝ) (b a r : ℝ) : ℝ :=
  a * b⁻¹ * W (a⁻¹ * b * r)

/-- Unfolding equation for `domainScaledGen`. -/
theorem domainScaledGen_def (W : ℝ → ℝ) (b a r : ℝ) :
    domainScaledGen W b a r = a * b⁻¹ * W (a⁻¹ * b * r) := rfl

/-- Evaluation identity $W_b^a(a r) = a W_b^1(r)$ for $a > 0$. -/
theorem domainScaledGen_mul {W : ℝ → ℝ} (b : ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    domainScaledGen W b a (a * r) = a * domainScaledGen W b 1 r := by
  simp only [domainScaledGen_def, inv_one, one_mul]
  rw [show a⁻¹ * b * (a * r) = b * r by field_simp [ha.ne']]
  ring

/-- Composition identity $(W_b^1)_1^a = W_b^a$ for any $a \in \mathbb{R}$. -/
theorem domainScaledGen_one_comp {W : ℝ → ℝ} (b a r : ℝ) :
    domainScaledGen (domainScaledGen W b 1) 1 a r = domainScaledGen W b a r := by
  simp only [domainScaledGen_def, inv_one, mul_one, one_mul]
  rw [show b * (a⁻¹ * r) = a⁻¹ * b * r by ring]
  ring

/-- Regularity predicate for a scalar Bregman generator $W$ on $[0, b]$ ($b > 0$):
$W \in C([0, b]) \cap C^1((0, b]) \cap C^2((0, b))$, $W'' > 0$ on $(0, b)$,
$\lim_{h \downarrow 0} W'(h) = -\infty$, and $r \mapsto r W''(r)$ non-decreasing on $(0, b)$. -/
@[expose] def IsRegularBregmanGenOn (b : ℝ) (W : ℝ → ℝ) : Prop :=
  0 < b ∧ ContinuousOn W (Icc 0 b) ∧ ContDiffOn ℝ 1 W (Ioc 0 b) ∧ ContDiffOn ℝ 2 W (Ioo 0 b) ∧
    (∀ r ∈ Ioo 0 b, 0 < iteratedDeriv 2 W r) ∧
    Tendsto (derivWithin W (Ioc 0 b)) (𝓝[>] 0) atBot ∧
    MonotoneOn (fun r ↦ r * iteratedDeriv 2 W r) (Ioo 0 b)

/-- Definitional equality for `IsRegularBregmanGenOn`. -/
theorem isRegularBregmanGenOn_def (b : ℝ) (W : ℝ → ℝ) :
    IsRegularBregmanGenOn b W =
      (0 < b ∧ ContinuousOn W (Icc 0 b) ∧ ContDiffOn ℝ 1 W (Ioc 0 b) ∧
        ContDiffOn ℝ 2 W (Ioo 0 b) ∧ (∀ r ∈ Ioo 0 b, 0 < iteratedDeriv 2 W r) ∧
        Tendsto (derivWithin W (Ioc 0 b)) (𝓝[>] 0) atBot ∧
        MonotoneOn (fun r ↦ r * iteratedDeriv 2 W r) (Ioo 0 b)) := rfl

/-- Logical characterization of `IsRegularBregmanGenOn`. -/
@[simp, grind =]
theorem isRegularBregmanGenOn_iff {b : ℝ} {W : ℝ → ℝ} :
    IsRegularBregmanGenOn b W ↔
      0 < b ∧ ContinuousOn W (Icc 0 b) ∧ ContDiffOn ℝ 1 W (Ioc 0 b) ∧
        ContDiffOn ℝ 2 W (Ioo 0 b) ∧ (∀ r ∈ Ioo 0 b, 0 < iteratedDeriv 2 W r) ∧
        Tendsto (derivWithin W (Ioc 0 b)) (𝓝[>] 0) atBot ∧
        MonotoneOn (fun r ↦ r * iteratedDeriv 2 W r) (Ioo 0 b) := Iff.rfl

/-- `IsRegularBregmanGenOn 1 W` is equivalent to `IsRegularBregmanGen W`. -/
theorem isRegularBregmanGenOn_one_iff {W : ℝ → ℝ} :
    IsRegularBregmanGenOn 1 W ↔ IsRegularBregmanGen W := by
  simp only [isRegularBregmanGenOn_iff, isRegularBregmanGen_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_one, h⟩⟩

/-- Every `IsRegularBregmanGenOn b W` generator is strictly convex on $[0, b]$. -/
theorem IsRegularBregmanGenOn.strictConvexOn {b : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) : StrictConvexOn ℝ (Icc 0 b) W :=
  strictConvexOn_of_deriv2_pos (convex_Icc 0 b) hW.2.1
    (by rw [interior_Icc, ← iteratedDeriv_eq_iterate]; exact hW.2.2.2.2.1)

/-- Boundary-safe derivative of `domainScaledGen W b a` on $(0, a]$. -/
theorem derivWithin_domainScaledGen {W : ℝ → ℝ} {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hW1 : ContDiffOn ℝ 1 W (Ioc 0 b)) {r : ℝ} (hr : r ∈ Ioc 0 a) :
    derivWithin (domainScaledGen W b a) (Ioc 0 a) r = derivWithin W (Ioc 0 b) (a⁻¹ * b * r) := by
  have hc_pos : 0 < a⁻¹ * b := mul_pos (inv_pos.mpr ha) hb
  have hmaps : MapsTo (fun t : ℝ ↦ a⁻¹ * b * t) (Ioc 0 a) (Ioc 0 b) := fun t ht ↦
    ⟨mul_pos hc_pos ht.1, by
      calc a⁻¹ * b * t ≤ a⁻¹ * b * a := mul_le_mul_of_nonneg_left ht.2 hc_pos.le
        _ = b := by field_simp [ha.ne']⟩
  have hW_at : HasDerivWithinAt W (derivWithin W (Ioc 0 b) (a⁻¹ * b * r)) (Ioc 0 b)
      (a⁻¹ * b * r) :=
    (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 b)).mp hW1).1 _
      (hmaps hr)).hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ a⁻¹ * b * t) (a⁻¹ * b) (Ioc 0 a) r := by
    simpa using (hasDerivWithinAt_id r (Ioc 0 a)).const_mul (a⁻¹ * b)
  have hcomp : HasDerivWithinAt (domainScaledGen W b a)
      ((a * b⁻¹) * (derivWithin W (Ioc 0 b) (a⁻¹ * b * r) * (a⁻¹ * b))) (Ioc 0 a) r :=
    ((hW_at.comp r hlin hmaps).const_mul (a * b⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have hval : (a * b⁻¹) * (derivWithin W (Ioc 0 b) (a⁻¹ * b * r) * (a⁻¹ * b)) =
      derivWithin W (Ioc 0 b) (a⁻¹ * b * r) := by
    field_simp [ha.ne', hb.ne']
  rw [hval] at hcomp
  exact hcomp.derivWithin (uniqueDiffOn_Ioc 0 a r hr)

/-- Ordinary derivative of `domainScaledGen W b a` on $(0, a)$. -/
theorem deriv_domainScaledGen {W : ℝ → ℝ} {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hW2 : ContDiffOn ℝ 2 W (Ioo 0 b)) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    deriv (domainScaledGen W b a) r = deriv W (a⁻¹ * b * r) := by
  have hc_pos : 0 < a⁻¹ * b := mul_pos (inv_pos.mpr ha) hb
  have hr' : a⁻¹ * b * r ∈ Ioo 0 b :=
    ⟨mul_pos hc_pos hr.1, by
      calc a⁻¹ * b * r < a⁻¹ * b * a := mul_lt_mul_of_pos_left hr.2 hc_pos
        _ = b := by field_simp [ha.ne']⟩
  have hW_at : HasDerivAt W (deriv W (a⁻¹ * b * r)) (a⁻¹ * b * r) := by
    have hd_at := (hW2.differentiableOn_iteratedDerivWithin (by norm_num : (0 : WithTop ℕ∞) < 2)
      isOpen_Ioo.uniqueDiffOn _ hr').differentiableAt (isOpen_Ioo.mem_nhds hr')
    rw [iteratedDerivWithin_zero] at hd_at
    exact hd_at.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ a⁻¹ * b * t) (a⁻¹ * b) r := by
    simpa using (hasDerivAt_id r).const_mul (a⁻¹ * b)
  have hcomp := (hW_at.comp r hlin).const_mul (a * b⁻¹)
  have hval : (a * b⁻¹) * (deriv W (a⁻¹ * b * r) * (a⁻¹ * b)) = deriv W (a⁻¹ * b * r) := by
    field_simp [ha.ne', hb.ne']
  rw [hval] at hcomp
  exact hcomp.deriv

/-- Second derivative of `domainScaledGen W b a` on $(0, a)$:
$(W_b^a)''(r) = a^{-1} b W''(a^{-1} b r)$. -/
theorem iteratedDeriv_two_domainScaledGen {W : ℝ → ℝ} {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hW2 : ContDiffOn ℝ 2 W (Ioo 0 b)) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    iteratedDeriv 2 (domainScaledGen W b a) r = a⁻¹ * b * iteratedDeriv 2 W (a⁻¹ * b * r) := by
  have hc_pos : 0 < a⁻¹ * b := mul_pos (inv_pos.mpr ha) hb
  have hr' : a⁻¹ * b * r ∈ Ioo 0 b :=
    ⟨mul_pos hc_pos hr.1, by
      calc a⁻¹ * b * r < a⁻¹ * b * a := mul_lt_mul_of_pos_left hr.2 hc_pos
        _ = b := by field_simp [ha.ne']⟩
  have hev : deriv (domainScaledGen W b a) =ᶠ[𝓝 r] fun t ↦ deriv W (a⁻¹ * b * t) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ deriv_domainScaledGen hb ha hW2 ht
  have hd_W : HasDerivAt (deriv W) (iteratedDeriv 2 W (a⁻¹ * b * r)) (a⁻¹ * b * r) := by
    have hd_at := (hW2.differentiableOn_iteratedDerivWithin (by norm_num : (1 : WithTop ℕ∞) < 2)
      isOpen_Ioo.uniqueDiffOn _ hr').differentiableAt (isOpen_Ioo.mem_nhds hr')
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd_at' : DifferentiableAt ℝ (deriv W) (a⁻¹ * b * r) :=
      hd_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hr')
        fun _ hx ↦ by rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one])
    exact hd_at'.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ a⁻¹ * b * t) (a⁻¹ * b) r := by
    simpa using (hasDerivAt_id r).const_mul (a⁻¹ * b)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hd_comp := hd_W.comp r hlin
  simpa [Function.comp_def, mul_comm] using hd_comp.deriv

/-- Domain scaling preserves regularity: if `IsRegularBregmanGenOn b W` and $a > 0$, then
`IsRegularBregmanGenOn a (domainScaledGen W b a)`. -/
theorem isRegularBregmanGenOn_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) :
    IsRegularBregmanGenOn a (domainScaledGen W b a) := by
  have hb := hW.1
  have hc_pos : 0 < a⁻¹ * b := mul_pos (inv_pos.mpr ha) hb
  have hmaps_Icc : MapsTo (fun t : ℝ ↦ a⁻¹ * b * t) (Icc 0 a) (Icc 0 b) := fun t ht ↦
    ⟨mul_nonneg hc_pos.le ht.1, by
      calc a⁻¹ * b * t ≤ a⁻¹ * b * a := mul_le_mul_of_nonneg_left ht.2 hc_pos.le
        _ = b := by field_simp [ha.ne']⟩
  have hmaps_Ioc : MapsTo (fun t : ℝ ↦ a⁻¹ * b * t) (Ioc 0 a) (Ioc 0 b) := fun t ht ↦
    ⟨mul_pos hc_pos ht.1, by
      calc a⁻¹ * b * t ≤ a⁻¹ * b * a := mul_le_mul_of_nonneg_left ht.2 hc_pos.le
        _ = b := by field_simp [ha.ne']⟩
  have hmaps_Ioo : MapsTo (fun t : ℝ ↦ a⁻¹ * b * t) (Ioo 0 a) (Ioo 0 b) := fun t ht ↦
    ⟨mul_pos hc_pos ht.1, by
      calc a⁻¹ * b * t < a⁻¹ * b * a := mul_lt_mul_of_pos_left ht.2 hc_pos
        _ = b := by field_simp [ha.ne']⟩
  have hlin_cd : ContDiff ℝ 2 (fun t : ℝ ↦ a⁻¹ * b * t) :=
    contDiff_const.mul contDiff_id
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul
      (hW.2.1.comp (continuousOn_const.mul continuousOn_id) hmaps_Icc)
  · exact contDiffOn_const.mul
      (hW.2.2.1.comp (hlin_cd.contDiffOn.of_le (by norm_num)) hmaps_Ioc)
  · exact contDiffOn_const.mul (hW.2.2.2.1.comp hlin_cd.contDiffOn hmaps_Ioo)
  · intro r hr
    rw [iteratedDeriv_two_domainScaledGen hb ha hW.2.2.2.1 hr]
    exact mul_pos hc_pos (hW.2.2.2.2.1 _ (hmaps_Ioo hr))
  · have ht_map : Tendsto (fun t : ℝ ↦ a⁻¹ * b * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul (a⁻¹ * b),
        Eventually.mono self_mem_nhdsWithin fun _ ht ↦ mul_pos hc_pos ht⟩
    have heq : derivWithin (domainScaledGen W b a) (Ioc 0 a) =ᶠ[𝓝[>] 0]
        fun t ↦ derivWithin W (Ioc 0 b) (a⁻¹ * b * t) :=
      Eventually.mono (Ioc_mem_nhdsGT ha) fun t ht ↦
        derivWithin_domainScaledGen hb ha hW.2.2.1 ht
    rw [tendsto_congr' heq]
    exact hW.2.2.2.2.2.1.comp ht_map
  · intro r₁ hr₁ r₂ hr₂ hle
    change r₁ * iteratedDeriv 2 (domainScaledGen W b a) r₁ ≤
      r₂ * iteratedDeriv 2 (domainScaledGen W b a) r₂
    rw [iteratedDeriv_two_domainScaledGen hb ha hW.2.2.2.1 hr₁,
      iteratedDeriv_two_domainScaledGen hb ha hW.2.2.2.1 hr₂]
    rw [show r₁ * (a⁻¹ * b * iteratedDeriv 2 W (a⁻¹ * b * r₁)) =
        (a⁻¹ * b * r₁) * iteratedDeriv 2 W (a⁻¹ * b * r₁) by ring,
      show r₂ * (a⁻¹ * b * iteratedDeriv 2 W (a⁻¹ * b * r₂)) =
        (a⁻¹ * b * r₂) * iteratedDeriv 2 W (a⁻¹ * b * r₂) by ring]
    exact hW.2.2.2.2.2.2 (hmaps_Ioo hr₁) (hmaps_Ioo hr₂)
      (mul_le_mul_of_nonneg_left hle hc_pos.le)

/-- Unit-interval normalization $U := W_b^1$ is a regular Bregman generator on $[0, 1]$. -/
theorem isRegularBregmanGen_domainScaledGen_one {b : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) :
    IsRegularBregmanGen (domainScaledGen W b 1) :=
  isRegularBregmanGenOn_one_iff.mp (isRegularBregmanGenOn_domainScaledGen hW zero_lt_one)

/-- Regularity on $[0, 1]$ for the domain-scaled generator $W_b^q$ when $q \ge 1$. -/
theorem isRegularBregmanGen_domainScaledGen_of_one_le {b q : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (hq : 1 ≤ q) :
    IsRegularBregmanGen (domainScaledGen W b q) := by
  have hWq := isRegularBregmanGenOn_domainScaledGen hW (zero_lt_one.trans_le hq)
  have hsub_Icc : (Icc (0 : ℝ) 1) ⊆ Icc 0 q := fun _ ht ↦ ⟨ht.1, ht.2.trans hq⟩
  have hsub_Ioc : (Ioc (0 : ℝ) 1) ⊆ Ioc 0 q := fun _ ht ↦ ⟨ht.1, ht.2.trans hq⟩
  have hsub_Ioo : (Ioo (0 : ℝ) 1) ⊆ Ioo 0 q := fun _ ht ↦ ⟨ht.1, ht.2.trans_le hq⟩
  have hev_deriv : unitDeriv (domainScaledGen W b q) =ᶠ[𝓝[>] 0]
      derivWithin (domainScaledGen W b q) (Ioc 0 q) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hd_q : HasDerivWithinAt (domainScaledGen W b q)
        (derivWithin (domainScaledGen W b q) (Ioc 0 q) t) (Ioc 0 q) t :=
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 q)).mp hWq.2.2.1).1 t
        (hsub_Ioc ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt
    rw [unitDeriv_def]
    exact (hd_q.mono hsub_Ioc).derivWithin (uniqueDiffOn_Ioc 0 1 t ⟨ht.1, ht.2.le⟩)
  refine ⟨hWq.2.1.mono hsub_Icc, hWq.2.2.1.mono hsub_Ioc, hWq.2.2.2.1.mono hsub_Ioo,
    fun r hr ↦ hWq.2.2.2.2.1 r (hsub_Ioo hr), (tendsto_congr' hev_deriv).mpr hWq.2.2.2.2.2.1,
    hWq.2.2.2.2.2.2.mono hsub_Ioo⟩

/-- Boundary normalization equivalence on $[0, b]$ and $[0, a]$:
$W(0) = W(b) = 0 \wedge W'(b) = 1 \iff W_b^a(0) = W_b^a(a) = 0 \wedge (W_b^a)'(a) = 1$. -/
theorem domainScaledGen_normalized_iff {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) :
    (W 0 = 0 ∧ W b = 0 ∧ derivWithin W (Ioc 0 b) b = 1) ↔
      (domainScaledGen W b a 0 = 0 ∧ domainScaledGen W b a a = 0 ∧
        derivWithin (domainScaledGen W b a) (Ioc 0 a) a = 1) := by
  have hb := hW.1
  have h0 : domainScaledGen W b a 0 = (a * b⁻¹) * W 0 := by simp [domainScaledGen_def]
  have ha_eq : domainScaledGen W b a a = (a * b⁻¹) * W b := by
    simp only [domainScaledGen_def]
    rw [show a⁻¹ * b * a = b by field_simp [ha.ne']]
  have hd : derivWithin (domainScaledGen W b a) (Ioc 0 a) a = derivWithin W (Ioc 0 b) b := by
    rw [derivWithin_domainScaledGen hb ha hW.2.2.1 ⟨ha, le_rfl⟩,
      show a⁻¹ * b * a = b by field_simp [ha.ne']]
  have hmul_ne : a * b⁻¹ ≠ 0 := (mul_pos ha (inv_pos.mpr hb)).ne'
  rw [h0, ha_eq, hd]
  simp only [mul_eq_zero, hmul_ne, false_or]

/-! ### 2. Scaled Bregman Divergences and Objective Covariance on $[0, a]$ -/

/-- Real-valued scalar Bregman divergence on $[0, b]$ for $r \in [0, b]$ and $r_0 \in (0, b]$. -/
@[expose] noncomputable def scalarBregmanOnReal (b : ℝ) (W : ℝ → ℝ) (r r₀ : ℝ) : ℝ :=
  W r - W r₀ - (r - r₀) * derivWithin W (Ioc 0 b) r₀

/-- Unfolding equation for `scalarBregmanOnReal`. -/
theorem scalarBregmanOnReal_def (b : ℝ) (W : ℝ → ℝ) (r r₀ : ℝ) :
    scalarBregmanOnReal b W r r₀ = W r - W r₀ - (r - r₀) * derivWithin W (Ioc 0 b) r₀ := rfl

/-- When $b = 1$, `scalarBregmanOnReal 1` coincides with `scalarBregmanReal`. -/
theorem scalarBregmanOnReal_one (W : ℝ → ℝ) (r r₀ : ℝ) :
    scalarBregmanOnReal 1 W r r₀ = scalarBregmanReal W r r₀ := rfl

/-- When $0 < a \le 1$ and $U \in C^1((0, 1])$, `scalarBregmanOnReal a U` agrees with
`scalarBregmanReal U` for $r_0 \in (0, a]$. -/
theorem scalarBregmanOnReal_eq_scalarBregmanReal_of_le {U : ℝ → ℝ}
    (hU1 : ContDiffOn ℝ 1 U (Ioc 0 1)) {a : ℝ} (ha1 : a ≤ 1)
    (r : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 a) :
    scalarBregmanOnReal a U r r₀ = scalarBregmanReal U r r₀ := by
  have hr₀_1 : r₀ ∈ Ioc 0 1 := ⟨hr₀.1, hr₀.2.trans ha1⟩
  have hd_1 : HasDerivWithinAt U (unitDeriv U r₀) (Ioc 0 1) r₀ := by
    rw [unitDeriv_def]
    exact (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 1)).mp hU1).1 r₀
      hr₀_1).hasDerivWithinAt
  have hd_sub : HasDerivWithinAt U (unitDeriv U r₀) (Ioc 0 a) r₀ :=
    hd_1.mono fun _ (ht : _ ∈ Ioc 0 a) ↦ ⟨ht.1, ht.2.trans ha1⟩
  rw [scalarBregmanOnReal_def, scalarBregmanReal_def,
    hd_sub.derivWithin (uniqueDiffOn_Ioc 0 a r₀ hr₀)]

/-- Scaling identity for scalar Bregman divergences:
$d_{W_b^a}(r, r_0) = a \, d_{W_b^1}(a^{-1} r, a^{-1} r_0)$ for $a > 0$, $r_0 \in (0, a]$. -/
theorem scalarBregmanOnReal_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) (r : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 a) :
    scalarBregmanOnReal a (domainScaledGen W b a) r r₀ =
      a * scalarBregmanReal (domainScaledGen W b 1) (a⁻¹ * r) (a⁻¹ * r₀) := by
  have hb := hW.1
  have hr₀' : a⁻¹ * r₀ ∈ Ioc 0 1 := ⟨mul_pos (inv_pos.mpr ha) hr₀.1, by
    calc a⁻¹ * r₀ ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left hr₀.2 (inv_pos.mpr ha).le
      _ = 1 := inv_mul_cancel₀ ha.ne'⟩
  have h1 := derivWithin_domainScaledGen hb ha hW.2.2.1 hr₀
  have h2 := derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 hr₀'
  have hd_eq : derivWithin (domainScaledGen W b a) (Ioc 0 a) r₀ =
      unitDeriv (domainScaledGen W b 1) (a⁻¹ * r₀) := by
    rw [unitDeriv_def, h1, h2, inv_one, one_mul, show a⁻¹ * b * r₀ = b * (a⁻¹ * r₀) by ring]
  have hW_r : domainScaledGen W b a r = a * domainScaledGen W b 1 (a⁻¹ * r) := by
    simpa [mul_inv_cancel_left₀ ha.ne'] using domainScaledGen_mul b ha (a⁻¹ * r)
  have hW_r₀ : domainScaledGen W b a r₀ = a * domainScaledGen W b 1 (a⁻¹ * r₀) := by
    simpa [mul_inv_cancel_left₀ ha.ne'] using domainScaledGen_mul b ha (a⁻¹ * r₀)
  rw [scalarBregmanOnReal_def, scalarBregmanReal_def, hd_eq, hW_r, hW_r₀]
  have ha_cancel : a * (a⁻¹ * r - a⁻¹ * r₀) = r - r₀ := by field_simp [ha.ne']
  calc a * domainScaledGen W b 1 (a⁻¹ * r) - a * domainScaledGen W b 1 (a⁻¹ * r₀) -
        (r - r₀) * unitDeriv (domainScaledGen W b 1) (a⁻¹ * r₀)
      = a * domainScaledGen W b 1 (a⁻¹ * r) - a * domainScaledGen W b 1 (a⁻¹ * r₀) -
          (a * (a⁻¹ * r - a⁻¹ * r₀)) * unitDeriv (domainScaledGen W b 1) (a⁻¹ * r₀) := by
        rw [ha_cancel]
    _ = a * (domainScaledGen W b 1 (a⁻¹ * r) - domainScaledGen W b 1 (a⁻¹ * r₀) -
          (a⁻¹ * r - a⁻¹ * r₀) * unitDeriv (domainScaledGen W b 1) (a⁻¹ * r₀)) := by ring

/-- Dual domain-scaling identity for a regular generator $U$ on $[0, 1]$ and $0 < a \le 1$:
$d_U(a r, a r_0) = a \, d_{U_1^{a^{-1}}}(r, r_0)$ for $r_0 \in (0, 1]$. -/
theorem scalarBregmanReal_scaled_eq_domainScaled {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (r : ℝ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 1) :
    scalarBregmanReal U (a * r) (a * r₀) =
      a * scalarBregmanReal (domainScaledGen U 1 a⁻¹) r r₀ := by
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  have h1_le : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hU1 := isRegularBregmanGenOn_one_iff.mpr hU
  have hU_inv := isRegularBregmanGenOn_domainScaledGen hU1 ha_inv
  have hd_inv : unitDeriv (domainScaledGen U 1 a⁻¹) r₀ = unitDeriv U (a * r₀) := by
    have hr₀_q : r₀ ∈ Ioc 0 a⁻¹ := ⟨hr₀.1, hr₀.2.trans h1_le⟩
    have hd_q : HasDerivWithinAt (domainScaledGen U 1 a⁻¹)
        (derivWithin (domainScaledGen U 1 a⁻¹) (Ioc 0 a⁻¹) r₀) (Ioc 0 a⁻¹) r₀ :=
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 a⁻¹)).mp hU_inv.2.2.1).1 r₀
        hr₀_q).hasDerivWithinAt
    have hd_1 : HasDerivWithinAt (domainScaledGen U 1 a⁻¹)
        (derivWithin (domainScaledGen U 1 a⁻¹) (Ioc 0 a⁻¹) r₀) (Ioc 0 1) r₀ :=
      hd_q.mono fun _ ht ↦ ⟨ht.1, ht.2.trans h1_le⟩
    rw [unitDeriv_def, hd_1.derivWithin (uniqueDiffOn_Ioc 0 1 r₀ hr₀),
      derivWithin_domainScaledGen zero_lt_one ha_inv hU.2.1 hr₀_q,
      unitDeriv_def, inv_inv, mul_one]
  rw [scalarBregmanReal_def, scalarBregmanReal_def, hd_inv,
    show domainScaledGen U 1 a⁻¹ r = a⁻¹ * U (a * r) by simp [domainScaledGen_def, inv_inv],
    show domainScaledGen U 1 a⁻¹ r₀ = a⁻¹ * U (a * r₀) by simp [domainScaledGen_def, inv_inv]]
  field_simp [ha.ne']

/-- Real-valued matrix/plan Bregman divergence on $[0, a]$ for $P, Q \in [0, a]^{I \times J}$. -/
@[expose] noncomputable def planBregmanOnReal (a : ℝ) (W : ℝ → ℝ) {I J : ℕ}
    (P Q : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  ∑ i, ∑ j, if Q i j = 0 then 0 else scalarBregmanOnReal a W (P i j) (Q i j)

/-- Unfolding equation for `planBregmanOnReal`. -/
theorem planBregmanOnReal_def (a : ℝ) (W : ℝ → ℝ) {I J : ℕ} (P Q : Matrix (Fin I) (Fin J) ℝ) :
    planBregmanOnReal a W P Q =
      ∑ i, ∑ j, if Q i j = 0 then 0 else scalarBregmanOnReal a W (P i j) (Q i j) := rfl

private lemma planBregmanOnReal_smul_eq_mul_planBregmanReal
    {a c : ℝ} (hc : c ≠ 0) (V W : ℝ → ℝ) {I J : ℕ} (P₁ P₂ Q : Matrix (Fin I) (Fin J) ℝ)
    (hcell : ∀ i j, Q i j ≠ 0 →
      scalarBregmanOnReal a V (P₁ i j) (c * Q i j) = c * scalarBregmanReal W (P₂ i j) (Q i j)) :
    planBregmanOnReal a V P₁ (c • Q) = c * planBregmanReal W P₂ Q := by
  rw [planBregmanOnReal_def, planBregmanReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hq0 : Q i j = 0
  · simp only [hq0, mul_zero, ↓reduceIte]
  · simp only [hq0, mul_ne_zero hc hq0, ↓reduceIte]
    exact hcell i j hq0

/-- Scaling identity for plan Bregman divergences:
$D_{W_b^a}(P, a (x \otimes y)) = a D_{W_b^1}(a^{-1} P, x \otimes y)$ for $a > 0$,
$x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and $P \in a \Pi(x, y)$. -/
theorem planBregmanOnReal_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (P : Matrix (Fin I) (Fin J) ℝ) :
    planBregmanOnReal a (domainScaledGen W b a) P (a • prodPlan x y) =
      a * planBregmanReal (domainScaledGen W b 1) (a⁻¹ • P) (prodPlan x y) := by
  have hQ_Icc : ∀ i j, prodPlan x y i j ∈ Icc 0 1 := fun i j ↦
    entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j
  refine planBregmanOnReal_smul_eq_mul_planBregmanReal ha.ne'
    (domainScaledGen W b a) (domainScaledGen W b 1) P (a⁻¹ • P) (prodPlan x y)
    fun i j hxy0 ↦ ?_
  have hr₀ : a * prodPlan x y i j ∈ Ioc 0 a :=
    ⟨mul_pos ha ((hQ_Icc i j).1.lt_of_ne (Ne.symm hxy0)),
      mul_le_of_le_one_right ha.le (hQ_Icc i j).2⟩
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [scalarBregmanOnReal_domainScaledGen hW ha (P i j) hr₀, inv_mul_cancel_left₀ ha.ne']

/-- Scaled plan Bregman divergence pullback identity for $U$ on $[0, 1]$ and $0 < a \le 1$:
$a^{-1} D_U(a P, a (x \otimes y)) = D_{U_1^{a^{-1}}}(P, x \otimes y)$. -/
theorem planBregmanOnReal_inv_mul_eq {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (P : Matrix (Fin I) (Fin J) ℝ) :
    a⁻¹ * planBregmanOnReal a U (a • P) (a • prodPlan x y) =
      planBregmanReal (domainScaledGen U 1 a⁻¹) P (prodPlan x y) := by
  have hQ_Icc : ∀ i j, prodPlan x y i j ∈ Icc 0 1 := fun i j ↦
    entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j
  have hplan : planBregmanOnReal a U (a • P) (a • prodPlan x y) =
      a * planBregmanReal (domainScaledGen U 1 a⁻¹) P (prodPlan x y) := by
    refine planBregmanOnReal_smul_eq_mul_planBregmanReal ha.ne'
      U (domainScaledGen U 1 a⁻¹) (a • P) P (prodPlan x y) fun i j hxy0 ↦ ?_
    have hr₀_1 : prodPlan x y i j ∈ Ioc 0 1 :=
      ⟨(hQ_Icc i j).1.lt_of_ne (Ne.symm hxy0), (hQ_Icc i j).2⟩
    have hr₀_a : a * prodPlan x y i j ∈ Ioc 0 a :=
      ⟨mul_pos ha hr₀_1.1, mul_le_of_le_one_right ha.le (hQ_Icc i j).2⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [scalarBregmanOnReal_eq_scalarBregmanReal_of_le hU.2.1 ha1 _ hr₀_a,
      scalarBregmanReal_scaled_eq_domainScaled hU ha ha1 (P i j) hr₀_1]
  rw [hplan, inv_mul_cancel_left₀ ha.ne']

/-- Regularized objective on $\Pi(a x, a y)$ with domain-scaled generator $W_b^a$. -/
@[expose] noncomputable def regObjectiveOn (a : ℝ) (W : ℝ → ℝ) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ)
    (P : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  transportCost C P + ε * planBregmanOnReal a W P (a • prodPlan x y)

/-- Unfolding equation for `regObjectiveOn`. -/
theorem regObjectiveOn_def (a : ℝ) (W : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ) (P : Matrix (Fin I) (Fin J) ℝ) :
    regObjectiveOn a W C x y ε P =
      transportCost C P + ε * planBregmanOnReal a W P (a • prodPlan x y) := rfl

/-- Objective scaling identity on $\Pi(a x, a y)$:
$\langle C, a \Pi \rangle + \varepsilon D_{W_b^a}(a \Pi, a (x \otimes y)) =
a (\langle C, \Pi \rangle + \varepsilon D_{W_b^1}(\Pi, x \otimes y))$. -/
theorem regObjectiveOn_smul {b a : ℝ} {W : ℝ → ℝ} (hW : IsRegularBregmanGenOn b W) (ha : 0 < a)
    {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (ε : ℝ)
    (P : Matrix (Fin I) (Fin J) ℝ) :
    regObjectiveOn a (domainScaledGen W b a) C x y ε (a • P) =
      a * regObjective (domainScaledGen W b 1) C x y ε P := by
  rw [regObjectiveOn_def, regObjective_def, transportCost_smul,
    planBregmanOnReal_domainScaledGen hW ha hx hy (a • P), inv_smul_smul₀ ha.ne']
  ring

/-- Minimizer existence, uniqueness, and exact scaling equivalence: under
`IsRegularBregmanGenOn b W`, $a > 0$, $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and
$\varepsilon > 0$, the scaled problem on $\Pi(a x, a y)$ has unique minimizer
$a \, \Pi^{W_b^1}(C, x, y, \varepsilon)$, and
$\inf_{\widetilde{\Pi} \in \Pi(a x, a y)} (\langle C, \widetilde{\Pi} \rangle +
\varepsilon D_{W_b^a}(\widetilde{\Pi}, a (x \otimes y))) =
a \inf_{\Pi \in \Pi(x, y)} (\langle C, \Pi \rangle + \varepsilon D_{W_b^1}(\Pi, x \otimes y))$. -/
theorem existsUnique_isMinOn_regObjectiveOn_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {ε : ℝ} (hε : 0 < ε) :
    let U := domainScaledGen W b 1
    let P_star := a • regPlan U C x y ε
    (∃! Q, Q ∈ transportPlans (a • x) (a • y) ∧
        IsMinOn (regObjectiveOn a (domainScaledGen W b a) C x y ε)
          (transportPlans (a • x) (a • y)) Q) ∧
      P_star ∈ transportPlans (a • x) (a • y) ∧
      IsMinOn (regObjectiveOn a (domainScaledGen W b a) C x y ε)
        (transportPlans (a • x) (a • y)) P_star ∧
      regObjectiveOn a (domainScaledGen W b a) C x y ε P_star =
        a * regObjective U C x y ε (regPlan U C x y ε) := by
  dsimp only
  let U := domainScaledGen W b 1
  have hU := isRegularBregmanGen_domainScaledGen_one hW
  let P0 := regPlan U C x y ε
  have hP0_mem : P0 ∈ transportPlans x y := regPlan_mem_transportPlans hU.isBregmanGen C hx hy hε
  have hP0_min : IsMinOn (regObjective U C x y ε) (transportPlans x y) P0 :=
    isMinOn_regPlan hU.isBregmanGen C hx hy hε
  have haP0_mem : a • P0 ∈ transportPlans (a • x) (a • y) := by
    rw [transportPlans_smul ha]
    exact Set.smul_mem_smul_set hP0_mem
  have haP0_min : IsMinOn (regObjectiveOn a (domainScaledGen W b a) C x y ε)
      (transportPlans (a • x) (a • y)) (a • P0) := by
    refine isMinOn_iff.mpr fun Q hQ ↦ ?_
    rw [transportPlans_smul ha] at hQ
    rcases hQ with ⟨R, hR, rfl⟩
    rw [regObjectiveOn_smul hW ha C hx hy ε P0, regObjectiveOn_smul hW ha C hx hy ε R]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hP0_min R hR) ha.le
  refine ⟨⟨a • P0, ⟨haP0_mem, haP0_min⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩, haP0_mem, haP0_min,
    regObjectiveOn_smul hW ha C hx hy ε P0⟩
  rw [transportPlans_smul ha] at hQ
  rcases hQ with ⟨R, hR, rfl⟩
  have hR_min : IsMinOn (regObjective U C x y ε) (transportPlans x y) R := by
    refine isMinOn_iff.mpr fun S hS ↦ ?_
    have haS : a • S ∈ transportPlans (a • x) (a • y) := by
      rw [transportPlans_smul ha]; exact Set.smul_mem_smul_set hS
    have hle := isMinOn_iff.mp hQmin (a • S) haS
    rw [regObjectiveOn_smul hW ha C hx hy ε R, regObjectiveOn_smul hW ha C hx hy ε S] at hle
    exact le_of_mul_le_mul_left hle ha
  rw [(regPlan_eq_of_isMinOn hU.isBregmanGen C hx hy hε hR hR_min).symm]

/-! ### 3. Scaled Error-Estimate Parameters and Simultaneous Scaling Theorem -/

/-- Bregman radius $\mathfrak{D}_W(a x, a y) := \sup_{\widetilde{\Pi} \in \Pi(a x, a y)}
D_W(\widetilde{\Pi}, a (x \otimes y))$ on $[0, a]$. -/
@[expose] noncomputable def bregmanRadiusOn (a : ℝ) (W : ℝ → ℝ) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  sSup ((fun Q ↦ planBregmanOnReal a W Q (a • prodPlan x y)) '' transportPlans (a • x) (a • y))

/-- Unfolding equation for `bregmanRadiusOn`. -/
theorem bregmanRadiusOn_def (a : ℝ) (W : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    bregmanRadiusOn a W x y =
      sSup ((fun Q ↦ planBregmanOnReal a W Q (a • prodPlan x y)) ''
        transportPlans (a • x) (a • y)) := rfl

/-- Radius parameter $R_{W_b^a}(a x, a y) := a R_{W_b^1}(x, y)$ solving
$(W_b^a)'(R) - (W_b^a)'(a - R) = a^{-1} \mathfrak{D}_{W_b^a}(a x, a y)$. -/
@[expose] noncomputable def radiusParamOn (b a : ℝ) (W : ℝ → ℝ) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  a * radiusParam (domainScaledGen W b 1) x y

/-- Unfolding equation for `radiusParamOn`. -/
theorem radiusParamOn_def (b a : ℝ) (W : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    radiusParamOn b a W x y = a * radiusParam (domainScaledGen W b 1) x y := rfl

/-- Curvature bound $\nu_{W_b^a}(a x, a y) := \sup_{r \in (0, R_{W_b^a}(a x, a y)]}
((W_b^a)'(a - r) + r (W_b^a)''(r))$. -/
@[expose] noncomputable def curvatureBoundOn (b a : ℝ) (W : ℝ → ℝ) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  sSup ((fun r ↦ derivWithin (domainScaledGen W b a) (Ioc 0 a) (a - r) +
      r * iteratedDeriv 2 (domainScaledGen W b a) r) ''
    Ioc 0 (radiusParamOn b a W x y))

/-- Unfolding equation for `curvatureBoundOn`. -/
theorem curvatureBoundOn_def (b a : ℝ) (W : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    curvatureBoundOn b a W x y =
      sSup ((fun r ↦ derivWithin (domainScaledGen W b a) (Ioc 0 a) (a - r) +
          r * iteratedDeriv 2 (domainScaledGen W b a) r) ''
        Ioc 0 (radiusParamOn b a W x y)) := rfl

/-- Inverse derivative $e_{W_b^a}(\tau) := a e_{W_b^1}(\tau)$ for the domain-scaled generator
$W_b^a$. -/
@[expose] noncomputable def derivInvOn (b a : ℝ) (W : ℝ → ℝ) (τ : ℝ) : ℝ :=
  a * derivInv (domainScaledGen W b 1) τ

/-- Unfolding equation for `derivInvOn`. -/
theorem derivInvOn_def (b a : ℝ) (W : ℝ → ℝ) (τ : ℝ) :
    derivInvOn b a W τ = a * derivInv (domainScaledGen W b 1) τ := rfl

/-- Scaling identity $\mathfrak{D}_{W_b^a}(a x, a y) = a \mathfrak{D}_{W_b^1}(x, y)$ for $a > 0$,
$x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$. -/
theorem bregmanRadiusOn_domainScaledGen {b a : ℝ} {W : ℝ → ℝ} (hW : IsRegularBregmanGenOn b W)
    (ha : 0 < a) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    bregmanRadiusOn a (domainScaledGen W b a) x y =
      a * bregmanRadius (domainScaledGen W b 1) x y := by
  let U := domainScaledGen W b 1
  have hU := isRegularBregmanGen_domainScaledGen_one hW
  have himg : ((fun Q ↦ planBregmanOnReal a (domainScaledGen W b a) Q (a • prodPlan x y)) ''
        transportPlans (a • x) (a • y)) =
      (fun d ↦ a * d) '' ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y) := by
    ext y0
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [transportPlans_smul ha] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      refine ⟨P, hP, ?_⟩
      rw [planBregmanOnReal_domainScaledGen hW ha hx hy (a • P), inv_smul_smul₀ ha.ne']
    · rintro ⟨P, hP, rfl⟩
      have haP : a • P ∈ transportPlans (a • x) (a • y) := by
        rw [transportPlans_smul ha]; exact Set.smul_mem_smul_set hP
      refine ⟨a • P, haP, ?_⟩
      rw [planBregmanOnReal_domainScaledGen hW ha hx hy (a • P), inv_smul_smul₀ ha.ne']
  have hne : ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y).Nonempty :=
    ⟨planBregmanReal U (prodPlan x y) (prodPlan x y), prodPlan x y,
      prodPlan_mem_transportPlans hx hy, rfl⟩
  have hbdd := bddAbove_planBregmanReal_image hU.isBregmanGen y hx
  have hbdd' : BddAbove ((fun d ↦ a * d) ''
      ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y)) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨a * M, by rintro _ ⟨d, hd, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hd) ha.le⟩
  rw [bregmanRadiusOn_def, bregmanRadius_def, himg]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨d, hd, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hd) ha.le
  · have hle : sSup ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y) ≤
        a⁻¹ * sSup ((fun d ↦ a * d) ''
          ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y)) := by
      refine csSup_le hne fun d hd ↦ ?_
      have hd' := le_csSup hbdd' (mem_image_of_mem (fun z ↦ a * z) hd)
      rw [inv_mul_eq_div, le_div_iff₀' ha]
      linarith
    rw [inv_mul_eq_div, le_div_iff₀' ha] at hle
    linarith

/-- Defining identity for `radiusParamOn` and scaling of `curvatureBoundOn` and `derivInvOn`:
under `IsRegularBregmanGenOn b W`, $a > 0$, $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and
`IsNontrivialTransport C x y`, we have
$R_{W_b^a}(a x, a y) \in (a/2, a)$ solving $(W_b^a)'(R) - (W_b^a)'(a - R) =
a^{-1} \mathfrak{D}_{W_b^a}(a x, a y)$, $\nu_{W_b^a}(a x, a y) = \nu_{W_b^1}(x, y)$, and
$(W_b^a)'(e_{W_b^a}(\tau)) = \tau$ for $\tau \le (W_b^a)'(a)$. -/
theorem radiusParamOn_curvatureBoundOn_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    let U := domainScaledGen W b 1
    let R_a := radiusParamOn b a W x y
    R_a ∈ Ioo (a / 2) a ∧
      derivWithin (domainScaledGen W b a) (Ioc 0 a) R_a -
        derivWithin (domainScaledGen W b a) (Ioc 0 a) (a - R_a) =
        a⁻¹ * bregmanRadiusOn a (domainScaledGen W b a) x y ∧
      curvatureBoundOn b a W x y = curvatureBound U x y ∧
      (∀ τ ≤ derivWithin (domainScaledGen W b a) (Ioc 0 a) a,
        derivWithin (domainScaledGen W b a) (Ioc 0 a) (derivInvOn b a W τ) = τ) := by
  dsimp only
  let U := domainScaledGen W b 1
  let R := radiusParam U x y
  have hU := isRegularBregmanGen_domainScaledGen_one hW
  have hb := hW.1
  have hR_Ioo := (radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy).1
  have hR_Ioc : R ∈ Ioc 0 1 := ⟨by linarith [hR_Ioo.1], hR_Ioo.2.le⟩
  have h1mR_Ioc : 1 - R ∈ Ioc 0 1 := ⟨by linarith [hR_Ioo.2], by linarith [hR_Ioo.1]⟩
  have haR_Ioc : a * R ∈ Ioc 0 a := ⟨mul_pos ha hR_Ioc.1, mul_le_of_le_one_right ha.le hR_Ioc.2⟩
  have ha1mR_Ioc : a - a * R ∈ Ioc 0 a := by
    rw [show a - a * R = a * (1 - R) by ring]
    exact ⟨mul_pos ha h1mR_Ioc.1, mul_le_of_le_one_right ha.le h1mR_Ioc.2⟩
  have hspec := radiusParamScalar_spec hU (bregmanRadius_nonneg hU.isBregmanGen hx hy)
  change unitDeriv U R - unitDeriv U (1 - R) = bregmanRadius U x y at hspec
  have hD_scale := bregmanRadiusOn_domainScaledGen hW ha hx hy
  have hderiv_R : derivWithin (domainScaledGen W b a) (Ioc 0 a) (a * R) = unitDeriv U R := by
    rw [derivWithin_domainScaledGen hb ha hW.2.2.1 haR_Ioc,
      unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 hR_Ioc,
      inv_one, one_mul, show a⁻¹ * b * (a * R) = b * R by field_simp [ha.ne']]
  have hderiv_1mR : derivWithin (domainScaledGen W b a) (Ioc 0 a) (a - a * R) =
      unitDeriv U (1 - R) := by
    rw [derivWithin_domainScaledGen hb ha hW.2.2.1 ha1mR_Ioc,
      unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 h1mR_Ioc,
      inv_one, one_mul, show a⁻¹ * b * (a - a * R) = b * (1 - R) by field_simp [ha.ne']]
  have himg_nu : (fun r ↦ derivWithin (domainScaledGen W b a) (Ioc 0 a) (a - r) +
        r * iteratedDeriv 2 (domainScaledGen W b a) r) '' Ioc 0 (a * R) =
      (fun t ↦ unitDeriv U (1 - t) + t * iteratedDeriv 2 U t) '' Ioc 0 R := by
    ext y0
    simp only [mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have ht_mem : a⁻¹ * r ∈ Ioc 0 R := ⟨mul_pos (inv_pos.mpr ha) hr.1, by
        calc a⁻¹ * r ≤ a⁻¹ * (a * R) := mul_le_mul_of_nonneg_left hr.2 (inv_pos.mpr ha).le
          _ = R := inv_mul_cancel_left₀ ha.ne' R⟩
      have h1mt : 1 - a⁻¹ * r ∈ Ioc 0 1 :=
        ⟨by linarith [ht_mem.2, hR_Ioo.2], by linarith [ht_mem.1]⟩
      have har_Ioc : a - r ∈ Ioc 0 a := ⟨by linarith [hr.2, mul_lt_of_lt_one_right ha hR_Ioo.2],
        by linarith [hr.1]⟩
      have hr_Ioo : r ∈ Ioo 0 a := ⟨hr.1, hr.2.trans_lt (mul_lt_of_lt_one_right ha hR_Ioo.2)⟩
      have ht_Ioo : a⁻¹ * r ∈ Ioo 0 1 := ⟨ht_mem.1, ht_mem.2.trans_lt hR_Ioo.2⟩
      refine ⟨a⁻¹ * r, ht_mem, ?_⟩
      rw [derivWithin_domainScaledGen hb ha hW.2.2.1 har_Ioc,
        unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 h1mt,
        iteratedDeriv_two_domainScaledGen hb ha hW.2.2.2.1 hr_Ioo,
        iteratedDeriv_two_domainScaledGen hb zero_lt_one hW.2.2.2.1 ht_Ioo,
        inv_one, one_mul]
      have harg1 : a⁻¹ * b * (a - r) = b * (1 - a⁻¹ * r) := by field_simp [ha.ne']
      have harg2 : a⁻¹ * b * r = b * (a⁻¹ * r) := by field_simp [ha.ne']
      rw [harg1, harg2]
      ring
    · rintro ⟨t, ht, rfl⟩
      have hr_mem : a * t ∈ Ioc 0 (a * R) :=
        ⟨mul_pos ha ht.1, mul_le_mul_of_nonneg_left ht.2 ha.le⟩
      have h1mt : 1 - t ∈ Ioc 0 1 :=
        ⟨by linarith [ht.2, hR_Ioo.2], by linarith [ht.1]⟩
      have hat_Ioc : a - a * t ∈ Ioc 0 a := by
        rw [show a - a * t = a * (1 - t) by ring]
        exact ⟨mul_pos ha h1mt.1, mul_le_of_le_one_right ha.le h1mt.2⟩
      have hr_Ioo : a * t ∈ Ioo 0 a :=
        ⟨hr_mem.1, hr_mem.2.trans_lt (mul_lt_of_lt_one_right ha hR_Ioo.2)⟩
      have ht_Ioo : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans_lt hR_Ioo.2⟩
      refine ⟨a * t, hr_mem, ?_⟩
      rw [derivWithin_domainScaledGen hb ha hW.2.2.1 hat_Ioc,
        unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 h1mt,
        iteratedDeriv_two_domainScaledGen hb ha hW.2.2.2.1 hr_Ioo,
        iteratedDeriv_two_domainScaledGen hb zero_lt_one hW.2.2.2.1 ht_Ioo,
        inv_one, one_mul]
      have harg1 : a⁻¹ * b * (a - a * t) = b * (1 - t) := by field_simp [ha.ne']
      have harg2 : a⁻¹ * b * (a * t) = b * t := by field_simp [ha.ne']
      rw [harg1, harg2]
      have hmul_cancel : a * t * (a⁻¹ * b * iteratedDeriv 2 W (b * t)) =
          t * (b * iteratedDeriv 2 W (b * t)) := by field_simp [ha.ne']
      rw [hmul_cancel]
  refine ⟨⟨?_, mul_lt_of_lt_one_right ha hR_Ioo.2⟩, ?_, ?_, fun τ hτ ↦ ?_⟩
  · calc a / 2 = a * (1 / 2) := by ring
      _ < a * R := mul_lt_mul_of_pos_left hR_Ioo.1 ha
  · rw [radiusParamOn_def, hderiv_R, hderiv_1mR, hspec, hD_scale, inv_mul_cancel_left₀ ha.ne']
  · rw [curvatureBoundOn_def, radiusParamOn_def, himg_nu, curvatureBound_def,
      curvatureBoundScalar_def]
  · have hda_eq : derivWithin (domainScaledGen W b a) (Ioc 0 a) a = unitDeriv U 1 := by
      rw [derivWithin_domainScaledGen hb ha hW.2.2.1 ⟨ha, le_rfl⟩,
        unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 ⟨zero_lt_one, le_rfl⟩,
        inv_one, one_mul, mul_one, show a⁻¹ * b * a = b by field_simp [ha.ne']]
    have hτ' : τ ≤ unitDeriv U 1 := hda_eq ▸ hτ
    have he_mem := derivInv_mem_Ioc hU hτ'
    have hae_mem : a * derivInv U τ ∈ Ioc 0 a :=
      ⟨mul_pos ha he_mem.1, mul_le_of_le_one_right ha.le he_mem.2⟩
    have hleft_id : derivWithin (domainScaledGen W b a) (Ioc 0 a) (a * derivInv U τ) =
        unitDeriv U (derivInv U τ) := by
      rw [derivWithin_domainScaledGen hb ha hW.2.2.1 hae_mem,
        show a⁻¹ * b * (a * derivInv U τ) = b * derivInv U τ by field_simp [ha.ne'],
        unitDeriv_def, derivWithin_domainScaledGen hb zero_lt_one hW.2.2.1 he_mem,
        inv_one, one_mul]
    rw [derivInvOn_def, hleft_id]
    exact unitDeriv_derivInv hU hτ'

/-- Scaling-invariant convergence estimate for the domain-scaled problem on $\Pi(a x, a y)$ with
generator $W_b^a$. -/
theorem regTransport_error_le_domainScaledGen {b a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha : 0 < a) {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) {ε : ℝ}
    (hε : ε ∈ regAdmissibleInterval (domainScaledGen W b 1) C x y) :
    let U := domainScaledGen W b 1
    let P_star := a • regPlan U C x y ε
    transportCost C P_star - optimalValue C (a • x) (a • y) ≤
      (suboptimalityGap C (a • x) (a • y) / a) *
        derivInvOn b a W
          (-suboptimalityGap C (a • x) (a • y) / (a * ε) +
            a⁻¹ * bregmanRadiusOn a (domainScaledGen W b a) x y +
            curvatureBoundOn b a W x y) := by
  dsimp only
  let U := domainScaledGen W b 1
  have hU := isRegularBregmanGen_domainScaledGen_one hW
  have hmain := regTransport_error_le hU hx hy hxy hε
  have hne : (transportPlans x y).Nonempty := ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy⟩
  have hopt_scale := optimalValue_smul C ha hne
  have hgap_scale := suboptimalityGap_smul C ha hxy
  have hD_scale := bregmanRadiusOn_domainScaledGen hW ha hx hy
  have hnu_scale := (radiusParamOn_curvatureBoundOn_domainScaledGen hW ha hx hy hxy).2.2.1
  rw [transportCost_smul, hopt_scale, ← mul_sub, hgap_scale,
    show a * suboptimalityGap C x y / a = suboptimalityGap C x y by field_simp [ha.ne'],
    derivInvOn_def,
    show -(a * suboptimalityGap C x y) / (a * ε) = -suboptimalityGap C x y / ε by
      field_simp [ha.ne'],
    hD_scale, show a⁻¹ * (a * bregmanRadius U x y) = bregmanRadius U x y by field_simp [ha.ne'],
    hnu_scale]
  rw [show suboptimalityGap C x y * (a * derivInv U (-suboptimalityGap C x y / ε +
      bregmanRadius U x y + curvatureBound U x y)) =
      a * (suboptimalityGap C x y * derivInv U (-suboptimalityGap C x y / ε +
        bregmanRadius U x y + curvatureBound U x y)) by ring]
  exact mul_le_mul_of_nonneg_left hmain ha.le

/-! ### 4. Mismatched Scaling and Source Discrepancy Proofs -/

/-- Mismatched-scaling objective identity: for regular $W$ on $[0, b]$,
$0 < \widetilde{a} \le a$, $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and $\varepsilon \in
\mathbb{R}$,
$\langle C, \widetilde{a} \Pi \rangle + \varepsilon D_{W_b^a}(\widetilde{a} \Pi,
\widetilde{a} (x \otimes y)) = \widetilde{a} (\langle C, \Pi \rangle + \varepsilon
D_{W_b^{a / \widetilde{a}}}(\Pi, x \otimes y))$. -/
theorem regObjectiveOn_mismatched_smul {b a_t a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha_t : 0 < a_t) (ha : 0 < a) (hle : a_t ≤ a)
    {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (ε : ℝ)
    (P : Matrix (Fin I) (Fin J) ℝ) :
    regObjectiveOn a (domainScaledGen W b a) C ((a_t / a) • x) y ε (a_t • P) =
      a_t * regObjective (domainScaledGen W b (a / a_t)) C x y ε P := by
  have hb := hW.1
  have hq_pos : 0 < a / a_t := div_pos ha ha_t
  have hq_ge : 1 ≤ a / a_t := (one_le_div ha_t).mpr hle
  have hscale_div : a • prodPlan ((a_t / a) • x) y = a_t • prodPlan x y := by
    ext i j
    simp only [Matrix.smul_apply, prodPlan_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ha.ne']
  have hQ_Icc : ∀ i j, prodPlan x y i j ∈ Icc 0 1 := fun i j ↦
    entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j
  have h_gen_eq : ∀ r : ℝ, domainScaledGen W b a (a_t * r) =
      a_t * domainScaledGen W b (a / a_t) r := fun r ↦ by
    simp only [domainScaledGen_def]
    have ha1 : a * b⁻¹ = a_t * ((a / a_t) * b⁻¹) := by field_simp [ha_t.ne']
    have ha2 : a⁻¹ * b * (a_t * r) = (a / a_t)⁻¹ * b * r := by field_simp [ha.ne', ha_t.ne']
    rw [ha1, ha2, mul_assoc]
  have hD_eq : planBregmanOnReal a (domainScaledGen W b a) (a_t • P)
        (a • prodPlan ((a_t / a) • x) y) =
      a_t * planBregmanReal (domainScaledGen W b (a / a_t)) P (prodPlan x y) := by
    rw [hscale_div]
    refine planBregmanOnReal_smul_eq_mul_planBregmanReal ha_t.ne'
      (domainScaledGen W b a) (domainScaledGen W b (a / a_t)) (a_t • P) P (prodPlan x y)
      fun i j hxy0 ↦ ?_
    have hr₀_pos : 0 < prodPlan x y i j := (hQ_Icc i j).1.lt_of_ne (Ne.symm hxy0)
    have hr₀_a : a_t * prodPlan x y i j ∈ Ioc 0 a :=
      ⟨mul_pos ha_t hr₀_pos, (mul_le_of_le_one_right ha_t.le (hQ_Icc i j).2).trans hle⟩
    have hr₀_q : prodPlan x y i j ∈ Ioc 0 (a / a_t) := ⟨hr₀_pos, (hQ_Icc i j).2.trans hq_ge⟩
    have hr₀_1 : prodPlan x y i j ∈ Ioc 0 1 := ⟨hr₀_pos, (hQ_Icc i j).2⟩
    have hW_q := isRegularBregmanGenOn_domainScaledGen hW hq_pos
    have hd_q : HasDerivWithinAt (domainScaledGen W b (a / a_t))
        (derivWithin (domainScaledGen W b (a / a_t)) (Ioc 0 (a / a_t)) (prodPlan x y i j))
        (Ioc 0 (a / a_t)) (prodPlan x y i j) :=
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 (a / a_t))).mp
        hW_q.2.2.1).1 _ hr₀_q).hasDerivWithinAt
    have hd_1 : HasDerivWithinAt (domainScaledGen W b (a / a_t))
        (derivWithin (domainScaledGen W b (a / a_t)) (Ioc 0 (a / a_t)) (prodPlan x y i j))
        (Ioc 0 1) (prodPlan x y i j) :=
      hd_q.mono fun _ ht ↦ ⟨ht.1, ht.2.trans hq_ge⟩
    have hderiv_1 : unitDeriv (domainScaledGen W b (a / a_t)) (prodPlan x y i j) =
        derivWithin (domainScaledGen W b (a / a_t)) (Ioc 0 (a / a_t)) (prodPlan x y i j) := by
      rw [unitDeriv_def]
      exact hd_1.derivWithin (uniqueDiffOn_Ioc 0 1 _ hr₀_1)
    have hd_match : derivWithin (domainScaledGen W b a) (Ioc 0 a) (a_t * prodPlan x y i j) =
        unitDeriv (domainScaledGen W b (a / a_t)) (prodPlan x y i j) := by
      rw [hderiv_1, derivWithin_domainScaledGen hb ha hW.2.2.1 hr₀_a,
        derivWithin_domainScaledGen hb hq_pos hW.2.2.1 hr₀_q,
        show a⁻¹ * b * (a_t * prodPlan x y i j) = (a / a_t)⁻¹ * b * prodPlan x y i j by
          field_simp [ha.ne', ha_t.ne']]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [scalarBregmanOnReal_def, scalarBregmanReal_def, hd_match, h_gen_eq (P i j),
      h_gen_eq (prodPlan x y i j)]
    ring
  rw [regObjectiveOn_def, regObjective_def, transportCost_smul, hD_eq]
  ring

/-- Minimizer existence, uniqueness, and exact mismatched-scaling reduction: for regular $W$ on
$[0, b]$, $0 < \widetilde{a} \le a$, $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and
$\varepsilon > 0$, the mismatched-scaling problem on $\Pi(\widetilde{a} x, \widetilde{a} y)$ with
$W_b^a$ has unique minimizer $\widetilde{a} \, \Pi^{W_b^{a / \widetilde{a}}}(C, x, y,
\varepsilon)$. -/
theorem existsUnique_isMinOn_regObjectiveOn_mismatched {b a_t a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha_t : 0 < a_t) (ha : 0 < a) (hle : a_t ≤ a)
    {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    let U_q := domainScaledGen W b (a / a_t)
    let P_star := a_t • regPlan U_q C x y ε
    (∃! Q, Q ∈ transportPlans (a_t • x) (a_t • y) ∧
        IsMinOn (regObjectiveOn a (domainScaledGen W b a) C ((a_t / a) • x) y ε)
          (transportPlans (a_t • x) (a_t • y)) Q) ∧
      P_star ∈ transportPlans (a_t • x) (a_t • y) ∧
      IsMinOn (regObjectiveOn a (domainScaledGen W b a) C ((a_t / a) • x) y ε)
        (transportPlans (a_t • x) (a_t • y)) P_star ∧
      regObjectiveOn a (domainScaledGen W b a) C ((a_t / a) • x) y ε P_star =
        a_t * regObjective U_q C x y ε (regPlan U_q C x y ε) := by
  dsimp only
  let U_q := domainScaledGen W b (a / a_t)
  have hUq := isRegularBregmanGen_domainScaledGen_of_one_le hW ((one_le_div ha_t).mpr hle)
  let P0 := regPlan U_q C x y ε
  have hP0_mem : P0 ∈ transportPlans x y := regPlan_mem_transportPlans hUq.isBregmanGen C hx hy hε
  have hP0_min : IsMinOn (regObjective U_q C x y ε) (transportPlans x y) P0 :=
    isMinOn_regPlan hUq.isBregmanGen C hx hy hε
  have haP0_mem : a_t • P0 ∈ transportPlans (a_t • x) (a_t • y) := by
    rw [transportPlans_smul ha_t]
    exact Set.smul_mem_smul_set hP0_mem
  have haP0_min : IsMinOn (regObjectiveOn a (domainScaledGen W b a) C ((a_t / a) • x) y ε)
      (transportPlans (a_t • x) (a_t • y)) (a_t • P0) := by
    refine isMinOn_iff.mpr fun Q hQ ↦ ?_
    rw [transportPlans_smul ha_t] at hQ
    rcases hQ with ⟨R, hR, rfl⟩
    rw [regObjectiveOn_mismatched_smul hW ha_t ha hle C hx hy ε P0,
      regObjectiveOn_mismatched_smul hW ha_t ha hle C hx hy ε R]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hP0_min R hR) ha_t.le
  refine ⟨⟨a_t • P0, ⟨haP0_mem, haP0_min⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩, haP0_mem, haP0_min,
    regObjectiveOn_mismatched_smul hW ha_t ha hle C hx hy ε P0⟩
  rw [transportPlans_smul ha_t] at hQ
  rcases hQ with ⟨R, hR, rfl⟩
  have hR_min : IsMinOn (regObjective U_q C x y ε) (transportPlans x y) R := by
    refine isMinOn_iff.mpr fun S hS ↦ ?_
    have haS : a_t • S ∈ transportPlans (a_t • x) (a_t • y) := by
      rw [transportPlans_smul ha_t]; exact Set.smul_mem_smul_set hS
    have hle_min := isMinOn_iff.mp hQmin (a_t • S) haS
    rw [regObjectiveOn_mismatched_smul hW ha_t ha hle C hx hy ε R,
      regObjectiveOn_mismatched_smul hW ha_t ha hle C hx hy ε S] at hle_min
    exact le_of_mul_le_mul_left hle_min ha_t
  rw [(regPlan_eq_of_isMinOn hUq.isBregmanGen C hx hy hε hR hR_min).symm]

/-- Discrepancy witness for `main.tex` line 1359: omitting the prefactor $\widetilde{a} \cdot$
produces $\Pi^{W_b^{a / \widetilde{a}}}(C, x, y, \varepsilon) \in \Pi(x, y)$, which fails to belong
to $\Pi(\widetilde{a} x, \widetilde{a} y)$ whenever $\widetilde{a} \ne 1$. -/
theorem regPlan_mismatched_not_mem_transportPlans_of_ne_one {b a_t a : ℝ} {W : ℝ → ℝ}
    (hW : IsRegularBregmanGenOn b W) (ha_t : 0 < a_t) (hle : a_t ≤ a)
    (hne : a_t ≠ 1) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    let P := regPlan (domainScaledGen W b (a / a_t)) C x y ε
    P ∈ transportPlans x y ∧ P ∉ transportPlans (a_t • x) (a_t • y) := by
  dsimp only
  have hUq := isRegularBregmanGen_domainScaledGen_of_one_le hW ((one_le_div ha_t).mpr hle)
  have hP := regPlan_mem_transportPlans hUq.isBregmanGen C hx hy hε
  refine ⟨hP, fun hmem ↦ ?_⟩
  have h1 : ∑ i, ∑ j, regPlan (domainScaledGen W b (a / a_t)) C x y ε i j = 1 :=
    sum_sum_eq_one_of_mem_transportPlans hx hP
  have h2 : ∑ i, ∑ j, regPlan (domainScaledGen W b (a / a_t)) C x y ε i j = a_t := by
    calc ∑ i, ∑ j, regPlan (domainScaledGen W b (a / a_t)) C x y ε i j
        = ∑ i, (a_t • x) i := Finset.sum_congr rfl fun i _ ↦ hmem.2.1 i
      _ = a_t * ∑ i, x i := by simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      _ = a_t := by rw [hx.2, mul_one]
  exact hne (h2.symm.trans h1)

/-- Discrepancy witness for `main.tex` line 1220: replacing $x \otimes y$ by $a^{-1} (x \otimes y)$
exits $\Pi(x, y)$ whenever $a \ne 1$, and violates the unit-interval bound $[0, 1]$ when
$0 < a < 1$. -/
theorem prodPlan_inv_smul_not_le_one {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) :
    (∀ {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ},
      x ∈ probSimplex I → y ∈ probSimplex J → a⁻¹ • prodPlan x y ∉ transportPlans x y) ∧
      (a < 1 →
        let x : Fin 1 → ℝ := ![1]
        let y : Fin 1 → ℝ := ![1]
        x ∈ probSimplex 1 ∧ y ∈ probSimplex 1 ∧ 1 < (a⁻¹ • prodPlan x y) 0 0) := by
  refine ⟨fun {I J x y} hx hy hmem ↦ ?_, fun ha1 ↦ ?_⟩
  · have hsum : ∑ i, ∑ j, (a⁻¹ • prodPlan x y) i j = 1 :=
      sum_sum_eq_one_of_mem_transportPlans hx hmem
    have hsum' : ∑ i, ∑ j, (a⁻¹ • prodPlan x y) i j = a⁻¹ := by
      have hprod := sum_sum_eq_one_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy)
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hprod, mul_one]
    have ha_inv : a⁻¹ = 1 := hsum'.symm.trans hsum
    exact hne (inv_inj.mp (ha_inv.trans inv_one.symm))
  · dsimp only
    let x : Fin 1 → ℝ := ![1]
    let y : Fin 1 → ℝ := ![1]
    have hx : x ∈ probSimplex 1 := ⟨fun i ↦ by fin_cases i; norm_num [x], by simp [x]⟩
    have hy : y ∈ probSimplex 1 := ⟨fun j ↦ by fin_cases j; norm_num [y], by simp [y]⟩
    refine ⟨hx, hy, ?_⟩
    simp only [Matrix.smul_apply, prodPlan_apply, smul_eq_mul, Matrix.cons_val_fin_one, mul_one]
    exact one_lt_inv₀ ha |>.mpr ha1

end Papers.arxiv_2309_11666
