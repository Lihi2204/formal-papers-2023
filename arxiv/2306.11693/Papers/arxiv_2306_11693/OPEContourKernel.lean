module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11693.CelestialContours
public import Papers.arxiv_2306_11693.PochhammerStructure

/-!
# Shared Mixed-Derivative, Laurent-Mode, and Parametric Contour Fubini Engine

This module provides the shared analytic and contour-integration engine for `arXiv:2306.11693v4`
under standard Lean axioms: finite Leibniz expansions and mixed-derivative commutation for
$\partial_{\bar z}^{p - x} \partial_{\bar w}^x (g(\bar w) / (\bar z - \bar w))$, iterated
derivatives of finite Laurent mode expansions, contour-residue evaluations around $0$ and $\bar w$,
and a parametric triple circle-integral Fubini vanishing theorem for holomorphic regular OPE
remainders.

## Main declarations

* `Papers.arxiv_2306_11693.iteratedDeriv_div_sub_sum`,
  `Papers.arxiv_2306_11693.iteratedDeriv_div_sub_comm`: explicit finite Leibniz expansion and
  mixed-derivative commutation for
  $\partial_{\bar z}^{p - x} \partial_{\bar w}^x (g(\bar w) / (\bar z - \bar w))$.
* `Papers.arxiv_2306_11693.iteratedDeriv_laurentMode_mul`: $x$-th derivative of a finite Laurent
  series multiplied by $\bar w^{k_1 + x - p - 1}$.
* `Papers.arxiv_2306_11693.contDiffAt_laurentModeSum`,
  `Papers.arxiv_2306_11693.contDiffAt_laurentModeSum_of_eq`: smoothness of finite Laurent mode
  expansions away from the origin.
* `Papers.arxiv_2306_11693.ne_zero_of_mem_sphere_zero_real`,
  `Papers.arxiv_2306_11693.ne_center_of_mem_sphere`,
  `Papers.arxiv_2306_11693.sep_sphere_zero`,
  `Papers.arxiv_2306_11693.sep_sphere_wBar`: separation estimates on origin-centered and
  $\bar w$-centered contour circles.
* `Papers.arxiv_2306_11693.circleIntegrable_congr`,
  `Papers.arxiv_2306_11693.circleIntegrable_const_mul`,
  `Papers.arxiv_2306_11693.circleIntegrable_zpow_mul_sub_zpow`: circle-integrability helpers
  for rational and Laurent integrands.
* `Papers.arxiv_2306_11693.contourResidue_mixedIteratedDeriv_eq_sum`,
  `Papers.arxiv_2306_11693.contourResidue_zero_eq_neg_poch`: single-mode contour-residue
  reductions for mixed derivatives and negative-shift origin-centered contours.
* `Papers.arxiv_2306_11693.regular_triple_integrability_and_vanishing`: parametric Fubini
  integrability and Cauchy vanishing for regular OPE remainders holomorphic in $z$ on
  $\overline{B}(w, R_z)$.
-/

public section

namespace Papers.arxiv_2306_11693

open Filter Topology MeasureTheory Metric Set Complex

/-! ### Mixed-derivative Leibniz expansion and Laurent mode differentiation -/

section LeibnizAndLaurent

private lemma neg_one_pow_sq_mul (a : ℕ) : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma descPoch_neg_sub_one_eq_neg_one_pow_factorial_div {p x j : ℕ}
    (hxp : x ≤ p) (hjx : j ≤ x) :
    descPoch (-(p : ℂ) + (x : ℂ) - 1) (x - j) =
      (-1 : ℂ) ^ (x - j) * (((p - j).factorial : ℕ) : ℂ) /
        ((p - x).factorial : ℂ) := by
  rw [descPoch_eq_neg_one_pow_mul_ascPoch]
  have harg : -(-(p : ℂ) + (x : ℂ) - 1) = (((p - x + 1 : ℕ) : ℂ)) := by
    rw [Nat.cast_add, Nat.cast_sub hxp]; push_cast; ring
  rw [harg, ascPoch_natCast_eq_factorial_div (by omega),
    show p - x + 1 + (x - j) - 1 = p - j by omega,
    show p - x + 1 - 1 = p - x by omega]
  ring

private lemma contDiffAt_sub_zpow_right (n : ℤ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) (k : ℕ) :
    ContDiffAt ℂ k (fun v : ℂ ↦ (zBar - v) ^ n) wBar :=
  ((AnalyticAt.zpow analyticAt_id (sub_ne_zero.mpr hne)).contDiffAt).comp wBar
    (contDiffAt_const.sub contDiffAt_id)

private lemma contDiffAt_sub_zpow_left (n : ℤ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) (k : ℕ) :
    ContDiffAt ℂ k (fun u : ℂ ↦ (u - wBar) ^ n) zBar :=
  ((AnalyticAt.zpow analyticAt_id (sub_ne_zero.mpr hne)).contDiffAt).comp zBar
    (contDiffAt_id.sub contDiffAt_const)

private lemma iteratedDeriv_sub_zpow_right (n : ℤ) (k : ℕ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) :
    iteratedDeriv k (fun v : ℂ ↦ (zBar - v) ^ n) wBar =
      (-1 : ℂ) ^ k * descPoch (n : ℂ) k * (zBar - wBar) ^ (n - (k : ℤ)) := by
  have hshift := congrFun (iteratedDeriv_comp_const_sub k (fun u : ℂ ↦ u ^ n) zBar) wBar
  rw [smul_eq_mul] at hshift
  rw [hshift, iteratedDeriv_zpow n k (sub_ne_zero.mpr hne), descPoch_def]
  ring

/-- Explicit finite Leibniz expansion of the mixed antiholomorphic derivative
$\partial_{\bar z}^{p - x} \partial_{\bar w}^x \left(\frac{g(\bar w)}{\bar z - \bar w}\right)$:
for $\bar z \neq \bar w$, $x \le p$, and $g$ $C^x$-smooth at $\bar w$, it equals
$\sum_{j = 0}^x (-1)^{p - x} \binom{x}{j} (p - j)! \, g^{(j)}(\bar w)
(\bar z - \bar w)^{-p + j - 1}$. -/
theorem iteratedDeriv_div_sub_sum {g : ℂ → ℂ} {zBar wBar : ℂ} (hne : zBar ≠ wBar)
    {x p : ℕ} (hxp : x ≤ p) (hg : ContDiffAt ℂ x g wBar) :
    iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar =
      ∑ j ∈ Finset.range (x + 1),
        (-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j g wBar * (zBar - wBar) ^ (-(p : ℤ) + j - 1) := by
  have hev : (fun u : ℂ ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) =ᶠ[𝓝 zBar]
      (fun u : ℂ ↦ ∑ j ∈ Finset.range (x + 1),
        ((x.choose j : ℂ) * iteratedDeriv j g wBar * ((x - j).factorial : ℂ)) *
          (u - wBar) ^ (-((x - j : ℕ) : ℤ) - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with u hu
    have hinv_cd : ContDiffAt ℂ x (fun v : ℂ ↦ (u - v)⁻¹) wBar := by
      simpa using contDiffAt_sub_zpow_right (-1) hu x
    have hmul : (fun v : ℂ ↦ g v / (u - v)) = g * (fun v : ℂ ↦ (u - v)⁻¹) :=
      funext fun v ↦ div_eq_mul_inv (g v) (u - v)
    rw [hmul, iteratedDeriv_mul hg hinv_cd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_inv_sub_right (x - j) hu]; ring
  rw [hev.iteratedDeriv_eq (p - x),
    iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul
      (contDiffAt_sub_zpow_left (-((x - j : ℕ) : ℤ) - 1) hne (p - x))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_sub_zpow (-((x - j : ℕ) : ℤ) - 1) (p - x) hne, ← descPoch_def]
  have hdp :=
    descPoch_eq_neg_one_pow_mul_ascPoch ((-((x - j : ℕ) : ℤ) - 1 : ℤ) : ℂ) (p - x)
  rw [show -(((-((x - j : ℕ) : ℤ) - 1 : ℤ) : ℂ)) = (((x - j + 1 : ℕ) : ℂ)) by
      push_cast; ring,
    ascPoch_natCast_eq_factorial_div (by omega),
    show x - j + 1 + (p - x) - 1 = p - j by omega,
    show x - j + 1 - 1 = x - j by omega] at hdp
  have hfac : ((x - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdp, show (-((x - j : ℕ) : ℤ) - 1) - ((p - x : ℕ) : ℤ) = -(p : ℤ) + j - 1 by omega]
  field_simp [hfac]

/-- Commutativity of mixed antiholomorphic derivatives on $g(\bar w) / (\bar z - \bar w)$:
for $\bar z \neq \bar w$, $x \le p$, and $g$ $C^x$-smooth at $\bar w$,
$\partial_{\bar z}^{p - x} \partial_{\bar w}^x \left(\frac{g(\bar w)}{\bar z - \bar w}\right) =
(-1)^{p - x} (p - x)! \, \partial_{\bar w}^x
\left(g(\bar w) (\bar z - \bar w)^{-p + x - 1}\right)$. -/
theorem iteratedDeriv_div_sub_comm {g : ℂ → ℂ} {zBar wBar : ℂ} (hne : zBar ≠ wBar)
    {x p : ℕ} (hxp : x ≤ p) (hg : ContDiffAt ℂ x g wBar) :
    iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar =
      (-1 : ℂ) ^ (p - x) * ((p - x).factorial : ℂ) *
        iteratedDeriv x (fun v ↦ g v * (zBar - v) ^ (-(p : ℤ) + x - 1)) wBar := by
  rw [iteratedDeriv_div_sub_sum hne hxp hg]
  have hmul : (fun v : ℂ ↦ g v * (zBar - v) ^ (-(p : ℤ) + x - 1)) =
      g * (fun v : ℂ ↦ (zBar - v) ^ (-(p : ℤ) + x - 1)) := rfl
  rw [hmul, iteratedDeriv_mul hg (contDiffAt_sub_zpow_right (-(p : ℤ) + x - 1) hne x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_sub_zpow_right (-(p : ℤ) + x - 1) (x - j) hne,
    show ((-(p : ℤ) + (x : ℤ) - 1 : ℤ) : ℂ) = -(p : ℂ) + (x : ℂ) - 1 by push_cast; ring,
    descPoch_neg_sub_one_eq_neg_one_pow_factorial_div hxp hjx,
    show -(p : ℤ) + (x : ℤ) - 1 - ((x - j : ℕ) : ℤ) = -(p : ℤ) + (j : ℤ) - 1 by omega]
  have hfac : ((p - x).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]
  rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Explicit $x$-th derivative of a finite Laurent mode sum multiplied by
$\bar w^{k_1 + x - p - 1}$, valid for all $\bar w \neq 0$ and all integer shifts
$k_1 \in \mathbb{Z}$:
$\partial_{\bar w}^x \left(\sum_{r \in S} W_r \bar w^{-r} \cdot \bar w^{k_1 + x - p - 1}\right) =
\sum_{r \in S} [k_1 + x - p - 1 - r]_x W_r \bar w^{k_1 - p - 1 - r}$. -/
theorem iteratedDeriv_laurentMode_mul (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ)
    (k₁ : ℤ) (p x : ℕ) {wBar : ℂ} (hw : wBar ≠ 0) :
    iteratedDeriv x
        (fun v : ℂ ↦ (∑ r ∈ modeSet, W_shifted r * v ^ (-r)) * v ^ (k₁ + x - p - 1)) wBar =
      ∑ r ∈ modeSet,
        descPoch (k₁ + x - p - 1 - r : ℂ) x * W_shifted r * wBar ^ (k₁ - p - 1 - r) := by
  have hev :
      (fun v : ℂ ↦ (∑ r ∈ modeSet, W_shifted r * v ^ (-r)) * v ^ (k₁ + x - p - 1)) =ᶠ[𝓝 wBar]
      (fun v : ℂ ↦ ∑ r ∈ modeSet, W_shifted r * v ^ (k₁ + x - p - 1 - r)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, ← zpow_add₀ hv,
      show -r + (k₁ + (x : ℤ) - (p : ℤ) - 1) = k₁ + (x : ℤ) - (p : ℤ) - 1 - r by omega]
  have hcd : ∀ r ∈ modeSet,
      ContDiffAt ℂ x (fun v : ℂ ↦ W_shifted r * v ^ (k₁ + x - p - 1 - r)) wBar := fun r _ ↦
    contDiffAt_const.mul (AnalyticAt.zpow analyticAt_id hw).contDiffAt
  rw [hev.iteratedDeriv_eq x, iteratedDeriv_fun_sum hcd]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_zpow _ x hw, ← descPoch_def,
    show k₁ + (x : ℤ) - (p : ℤ) - 1 - r - (x : ℤ) = k₁ - (p : ℤ) - 1 - r by omega]
  push_cast
  ring

end LeibnizAndLaurent

/-! ### Contour separation, integrability, and parametric triple-integral Fubini engine -/

section ContourAndFubiniEngine

/-- Any finite Laurent mode expansion $v \mapsto \sum_{r \in S} W_r v^{-r}$ is $C^n$-smooth at
every point $\bar w \neq 0$. -/
theorem contDiffAt_laurentModeSum (modeSet : Finset ℤ) (W_shifted : ℤ → ℂ)
    {wBar : ℂ} (hw : wBar ≠ 0) (n : ℕ) :
    ContDiffAt ℂ n (fun v : ℂ ↦ ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) wBar :=
  ContDiffAt.sum fun _ _ ↦ contDiffAt_const.mul (AnalyticAt.zpow analyticAt_id hw).contDiffAt

/-- Any function agreeing on $\mathbb{C} \setminus \{0\}$ with a finite Laurent mode expansion
$v \mapsto \sum_{r \in S} W_r v^{-r}$ is $C^n$-smooth at every $\bar w \neq 0$. -/
theorem contDiffAt_laurentModeSum_of_eq {modeSet : Finset ℤ} {W_shifted : ℤ → ℂ}
    {g : ℂ → ℂ} {wBar : ℂ} (hw : wBar ≠ 0) (n : ℕ)
    (hg : ∀ v ≠ 0, g v = ∑ r ∈ modeSet, W_shifted r * v ^ (-r)) :
    ContDiffAt ℂ n g wBar := by
  refine (contDiffAt_laurentModeSum modeSet W_shifted hw n).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv using hg v hv

/-- Any point on a circle centered at $0$ of positive radius $\varepsilon_2 > 0$ is nonzero. -/
theorem ne_zero_of_mem_sphere_zero_real {wBar : ℂ} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hw : wBar ∈ sphere (0 : ℂ) ε₂) : wBar ≠ 0 := by
  rw [mem_sphere_zero_iff_norm] at hw
  intro h0; rw [h0, norm_zero] at hw; linarith

/-- Any point on a circle of positive radius $R > 0$ is distinct from its center $c$. -/
theorem ne_center_of_mem_sphere {z c : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ sphere c R) : z ≠ c := by
  rw [mem_sphere_iff_norm] at hz
  intro hEq; rw [hEq, sub_self, norm_zero] at hz; linarith

/-- Every point $\bar z$ on the circle $|\bar z| = \varepsilon_1$ with $0 < \varepsilon_1 <
\|\bar w\|$ satisfies $\bar z \neq 0$ and $\bar z \neq \bar w$. -/
theorem sep_sphere_zero {ε₁ : ℝ} {wBar : ℂ} (hε₁ : 0 < ε₁) (hwBar : ε₁ < ‖wBar‖) :
    ∀ zBar ∈ sphere (0 : ℂ) ε₁, zBar ≠ 0 ∧ zBar ≠ wBar := by
  intro zBar hzBar
  refine ⟨ne_zero_of_mem_sphere_zero_real hε₁ hzBar, fun hEq ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm, hEq] at hzBar; linarith

/-- Every point $\bar z$ on the circle $|\bar z - \bar w| = R_{\bar z}$ with
$0 < R_{\bar z} < \|\bar w\|$ satisfies $\bar z \neq 0$ and $\bar z \neq \bar w$. -/
theorem sep_sphere_wBar {R_zBar : ℝ} {wBar : ℂ} (hR : 0 < R_zBar)
    (hwBar : R_zBar < ‖wBar‖) :
    ∀ zBar ∈ sphere wBar R_zBar, zBar ≠ 0 ∧ zBar ≠ wBar := by
  intro zBar hzBar
  refine ⟨fun h0 ↦ ?_, ne_center_of_mem_sphere hR hzBar⟩
  rw [mem_sphere_iff_norm, h0, zero_sub, norm_neg] at hzBar; linarith

/-- Circle integrability on `sphere c R` ($R \ge 0$) is preserved under `EqOn` congruence on
`sphere c R`. -/
theorem circleIntegrable_congr {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f g : ℂ → ℂ}
    (hfg : EqOn f g (sphere c R)) (hf : CircleIntegrable f c R) :
    CircleIntegrable g c R := by
  rw [circleIntegrable_def] at hf ⊢
  have heq : (fun θ : ℝ ↦ g (circleMap c R θ)) = (fun θ : ℝ ↦ f (circleMap c R θ)) :=
    funext fun θ ↦ (hfg (circleMap_mem_sphere c hR θ)).symm
  rwa [heq]

/-- Left scalar multiplication by a complex constant preserves `CircleIntegrable`. -/
theorem circleIntegrable_const_mul {c : ℂ} {R : ℝ} (a : ℂ) {f : ℂ → ℂ}
    (hf : CircleIntegrable f c R) : CircleIntegrable (fun z ↦ a * f z) c R := by
  simpa only [smul_eq_mul] using hf.const_fun_smul (a := a)

/-- Circle integrability of $a \cdot \bar z^{k_1 - 1} (\bar z - \bar w)^n$ on `sphere c R`
whenever $R > 0$ and `sphere c R` avoids both $0$ and $\bar w$. -/
theorem circleIntegrable_zpow_mul_sub_zpow {c wBar : ℂ} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ zBar ∈ sphere c R, zBar ≠ 0 ∧ zBar ≠ wBar) (k₁ n : ℤ) (a : ℂ) :
    CircleIntegrable (fun zBar ↦ a * (zBar ^ (k₁ - 1) * (zBar - wBar) ^ n)) c R := by
  refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
  intro zBar hzBar
  obtain ⟨hz0, hzw⟩ := hsep zBar hzBar
  exact ((continuousAt_id.zpow₀ (k₁ - 1) (Or.inl hz0)).mul
    ((continuousAt_id.sub continuousAt_const).zpow₀ n
      (Or.inl (sub_ne_zero.mpr hzw)))).continuousWithinAt

/-- Circle integrability and finite Leibniz decomposition for the contour residue of
$\bar z^{k_1 - 1} \partial_{\bar z}^{p - x} \partial_{\bar w}^x
\left(\frac{g(\bar w)}{\bar z - \bar w}\right)$ on any circle `sphere c R` separated from
$0$ and $\bar w$. -/
theorem contourResidue_mixedIteratedDeriv_eq_sum {c wBar : ℂ} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ zBar ∈ sphere c R, zBar ≠ 0 ∧ zBar ≠ wBar) (k₁ : ℤ) {x p : ℕ} (hxp : x ≤ p)
    {g : ℂ → ℂ} (hg : ContDiffAt ℂ x g wBar) :
    CircleIntegrable
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar)
      c R ∧
    contourResidue c R
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar) =
      ∑ j ∈ Finset.range (x + 1),
        ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j g wBar) *
          contourResidue c R
            (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1)) := by
  have hcongr : EqOn
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar)
      (fun zBar ↦ ∑ j ∈ Finset.range (x + 1),
        ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j g wBar) *
          (zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1)))
      (sphere c R) := by
    intro zBar hzBar; dsimp only
    rw [iteratedDeriv_div_sub_sum (hsep zBar hzBar).2 hxp hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show -(p : ℤ) + (j : ℤ) - 1 = -(((p - j : ℕ) : ℤ)) - 1 by omega]; ring
  have hci_j : ∀ j ∈ Finset.range (x + 1),
      CircleIntegrable
        (fun zBar ↦ ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j g wBar) *
          (zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1))) c R :=
    fun j _ ↦ circleIntegrable_zpow_mul_sub_zpow hR hsep k₁ _ _
  refine ⟨circleIntegrable_congr hR.le hcongr.symm (CircleIntegrable.fun_sum _ hci_j), ?_⟩
  rw [contourResidue_congr hR.le hcongr, contourResidue_finset_sum _ c R _ hci_j]
  exact Finset.sum_congr rfl fun _ _ ↦ contourResidue_const_mul _ _ _ _

/-- Origin-centered contour residue evaluation for $k_1 \le 0$ and $0 < \varepsilon_1 <
\|\bar w\|$:
$\mathrm{Res}_0\bigl(\bar z^{k_1 - 1} (\bar z - \bar w)^{-r - 1}\bigr) =
-\frac{[k_1 - 1]_r}{r!}\, \bar w^{k_1 - 1 - r}$. -/
theorem contourResidue_zero_eq_neg_poch {ε₁ : ℝ} {wBar : ℂ}
    (hε₁ : 0 < ε₁) (hwBar : ε₁ < ‖wBar‖) {k₁ : ℤ} (hk₁ : k₁ ≤ 0) (r : ℕ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
      (-1 : ℂ) * ((descPoch ((k₁ : ℂ) - 1) r / (r.factorial : ℂ)) *
        wBar ^ (k₁ - 1 - (r : ℤ))) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k₁ = -(a : ℤ) := ⟨(-k₁).toNat, by omega⟩
  rw [contourResidue_zero_neg_zpow_mul_sub_neg_pow hε₁ hwBar a r, ← descPoch_def]
  have hfac_r : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have href := factorial_div_mul_descPoch_neg (K := ℂ) (k := a) (Nat.zero_le r)
  simp only [Nat.sub_zero, Nat.cast_zero, add_zero] at href
  have hdiv : descPoch (-(r : ℂ) - 1) a / (a.factorial : ℂ) =
      (-1 : ℂ) ^ (a + r) * (descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ)) := by
    have hfac_a : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [div_eq_iff hfac_a]
    have href' : (r.factorial : ℂ) * descPoch (-(r : ℂ) - 1) a =
        (-1 : ℂ) ^ (a + r) * descPoch (-(a : ℂ) - 1) r * (a.factorial : ℂ) :=
      (div_eq_iff hfac_a).mp (by simpa only [div_mul_eq_mul_div] using href)
    refine (mul_right_inj' hfac_r).mp ?_
    calc
      (r.factorial : ℂ) * descPoch (-(r : ℂ) - 1) a
        = (-1 : ℂ) ^ (a + r) * descPoch (-(a : ℂ) - 1) r * (a.factorial : ℂ) := href'
      _ = (-1 : ℂ) ^ (a + r) * ((r.factorial : ℂ) *
            (descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ))) * (a.factorial : ℂ) := by
            rw [mul_div_cancel₀ _ hfac_r]
      _ = (r.factorial : ℂ) * ((-1 : ℂ) ^ (a + r) *
            (descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ)) * (a.factorial : ℂ)) := by ring
  have hcast_r : (-(r : ℤ) - 1 : ℂ) = -(r : ℂ) - 1 := by push_cast; ring
  have hsign : (-1 : ℂ) ^ (-(r : ℤ) - 1 - (a : ℤ)) * (-1 : ℂ) ^ (a + r) = -1 := by
    have hz : (-1 : ℂ) ≠ 0 := by norm_num
    rw [← zpow_natCast (-1 : ℂ) (a + r), ← zpow_add₀ hz,
      show (-(r : ℤ) - 1 - (a : ℤ)) + ((a + r : ℕ) : ℤ) = -1 by omega, zpow_neg_one]
    norm_num
  rw [hcast_r, hdiv, show -(r : ℤ) - 1 - (a : ℤ) = -(a : ℤ) - 1 - (r : ℤ) by omega,
    show (((-(a : ℤ) : ℤ) : ℂ) - 1) = -(a : ℂ) - 1 by push_cast; ring]
  calc
    (-1 : ℂ) ^ (-(a : ℤ) - 1 - (r : ℤ)) *
        ((-1 : ℂ) ^ (a + r) * (descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ))) *
        wBar ^ (-(a : ℤ) - 1 - (r : ℤ))
      = ((-1 : ℂ) ^ (-(r : ℤ) - 1 - (a : ℤ)) * (-1 : ℂ) ^ (a + r)) *
          ((descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ)) *
            wBar ^ (-(a : ℤ) - 1 - (r : ℤ))) := by
          rw [show -(a : ℤ) - 1 - (r : ℤ) = -(r : ℤ) - 1 - (a : ℤ) by omega]; ring
    _ = (-1 : ℂ) * ((descPoch (-(a : ℂ) - 1) r / (r.factorial : ℂ)) *
          wBar ^ (-(a : ℤ) - 1 - (r : ℤ))) := by rw [hsign]

private lemma continuous_deriv_circleMap_indep (c : ℂ) (R : ℝ) :
    Continuous (fun θ : ℝ ↦ deriv (circleMap c R) θ) := by
  have heq :
      (fun θ : ℝ ↦ deriv (circleMap c R) θ) = (fun θ : ℝ ↦ circleMap 0 R θ * Complex.I) :=
    funext fun θ ↦ deriv_circleMap c R θ
  rw [heq]
  exact (continuous_circleMap 0 R).mul continuous_const

/-- Parametric triple circle-integral integrability and Fubini Cauchy vanishing for any regular
OPE remainder $R_{\mathrm{reg}}(z, \bar z, w, \bar w)$ jointly continuous on the three contour
circles $|z - w| = R_z$, $|\bar w| = \varepsilon_2$, and $|\bar z - c(\bar w)| = R_{\bar z}$
(avoiding $\bar z = 0$) and holomorphic in $z$ on $\overline{B}(w, R_z)$. -/
theorem regular_triple_integrability_and_vanishing {R_z R_zBar ε₂ : ℝ}
    (hRz : 0 < R_z) (hRzBar : 0 ≤ R_zBar) (hε₂ : 0 < ε₂)
    (c_zBar : ℂ → ℂ) (hc : Continuous c_zBar)
    (hzBar_ne : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (c_zBar wBar) R_zBar, zBar ≠ 0)
    (k₁ k₂ : ℤ) (w : ℂ) (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ)
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧
        q.2.1 ∈ sphere (c_zBar q.2.2) R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (c_zBar wBar) R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    (∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)
        (c_zBar wBar) R_zBar) ∧
    (∀ z ∈ sphere w R_z,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)) 0 ε₂) ∧
    CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))) w R_z ∧
    contourResidue w R_z (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))) = 0 := by
  let map3 : (ℝ × ℝ) × ℝ → ℂ × ℂ × ℂ := fun p ↦
    (circleMap w R_z p.1.1,
      circleMap (c_zBar (circleMap 0 ε₂ p.1.2)) R_zBar p.2,
      circleMap 0 ε₂ p.1.2)
  have hmap3_cont : Continuous map3 := by
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ (by fun_prop))
    have hc_pair : Continuous (fun q : ℂ × ℝ ↦ circleMap (c_zBar q.1) R_zBar q.2) := by
      change Continuous (fun q : ℂ × ℝ ↦ c_zBar q.1 + R_zBar * Complex.exp (q.2 * Complex.I))
      fun_prop
    exact hc_pair.comp (Continuous.prodMk ((continuous_circleMap 0 ε₂).comp (by fun_prop))
      (by fun_prop))
  have hR_pull : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      R_reg (map3 p).1 (map3 p).2.1 w (map3 p).2.2) :=
    hR_cont.comp_continuous hmap3_cont fun p ↦
      ⟨circleMap_mem_sphere w hRz.le p.1.1, circleMap_mem_sphere 0 hε₂.le p.1.2,
        circleMap_mem_sphere _ hRzBar p.2⟩
  have hzBar_pull_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (map3 p).2.1 ^ (k₁ - 1)) :=
    ((continuous_snd.comp hmap3_cont).fst).zpow₀ (k₁ - 1) fun p ↦
      Or.inl (hzBar_ne _ (circleMap_mem_sphere 0 hε₂.le p.1.2) _
        (circleMap_mem_sphere _ hRzBar p.2))
  have hwBar_pull_cont : Continuous (fun θ₃ : ℝ ↦ (circleMap 0 ε₂ θ₃) ^ (k₂ - 1)) :=
    (continuous_circleMap 0 ε₂).zpow₀ (k₂ - 1) fun θ₃ ↦
      Or.inl (ne_zero_of_mem_sphere_zero_real hε₂ (circleMap_mem_sphere 0 hε₂.le θ₃))
  let A : ℂ := (2 * Real.pi * Complex.I)⁻¹
  let G₂ : (ℝ × ℝ) → ℝ → ℂ := fun p₁₃ θ₂ ↦
    deriv (circleMap 0 R_zBar) θ₂ *
      ((map3 (p₁₃, θ₂)).2.1 ^ (k₁ - 1) * R_reg (map3 (p₁₃, θ₂)).1 (map3 (p₁₃, θ₂)).2.1 w
        (map3 (p₁₃, θ₂)).2.2)
  have hG₂_cont : Continuous G₂.uncurry :=
    ((continuous_deriv_circleMap_indep 0 R_zBar).comp continuous_snd).mul
      (hzBar_pull_cont.mul hR_pull)
  have hI₂_cont :
      Continuous (fun p₁₃ : ℝ × ℝ ↦ A * ∫ θ₂ in Icc 0 (2 * Real.pi), G₂ p₁₃ θ₂) :=
    continuous_const.mul (continuous_parametric_integral_of_continuous hG₂_cont isCompact_Icc)
  have hI₂_eq : ∀ θ₁ θ₃ : ℝ,
      contourResidue (c_zBar (circleMap 0 ε₂ θ₃)) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          R_reg (circleMap w R_z θ₁) zBar w (circleMap 0 ε₂ θ₃)) =
        A * ∫ θ₂ in Icc 0 (2 * Real.pi), G₂ (θ₁, θ₃) θ₂ := by
    intro θ₁ θ₃
    rw [contourResidue_def, circleIntegral_def_Icc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun θ₂ _ ↦ ?_
    dsimp [G₂, map3]; rw [deriv_circleMap, deriv_circleMap]
  let G₃ : ℝ → ℝ → ℂ := fun θ₁ θ₃ ↦
    deriv (circleMap 0 ε₂) θ₃ *
      ((circleMap 0 ε₂ θ₃) ^ (k₂ - 1) * (A * ∫ θ₂ in Icc 0 (2 * Real.pi), G₂ (θ₁, θ₃) θ₂))
  have hG₃_cont : Continuous G₃.uncurry :=
    ((continuous_deriv_circleMap_indep 0 ε₂).comp continuous_snd).mul
      ((hwBar_pull_cont.comp continuous_snd).mul hI₂_cont)
  have hI₃_cont : Continuous (fun θ₁ : ℝ ↦ A * ∫ θ₃ in Icc 0 (2 * Real.pi), G₃ θ₁ θ₃) :=
    continuous_const.mul (continuous_parametric_integral_of_continuous hG₃_cont isCompact_Icc)
  have hI₃_eq : ∀ θ₁ : ℝ,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg (circleMap w R_z θ₁) zBar w wBar)) =
        A * ∫ θ₃ in Icc 0 (2 * Real.pi), G₃ θ₁ θ₃ := by
    intro θ₁
    rw [contourResidue_def, circleIntegral_def_Icc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun θ₃ _ ↦ ?_
    dsimp [G₃]; rw [hI₂_eq]
  have hci₁ : ∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)
        (c_zBar wBar) R_zBar := by
    intro z hz wBar hwBar
    rw [circleIntegrable_def]
    refine (Continuous.mul ?_ ?_).intervalIntegrable 0 (2 * Real.pi)
    · exact (continuous_circleMap _ R_zBar).zpow₀ (k₁ - 1) fun θ₂ ↦
        Or.inl (hzBar_ne wBar hwBar _ (circleMap_mem_sphere _ hRzBar θ₂))
    · exact hR_cont.comp_continuous
        (continuous_const.prodMk ((continuous_circleMap _ R_zBar).prodMk continuous_const))
        fun θ₂ ↦ ⟨hz, hwBar, circleMap_mem_sphere _ hRzBar θ₂⟩
  have hci₂ : ∀ z ∈ sphere w R_z,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)) 0 ε₂ := by
    intro z hz
    rw [circleIntegrable_def]
    let Hz : ℝ → ℝ → ℂ := fun θ₃ θ₂ ↦
      deriv (circleMap 0 R_zBar) θ₂ *
        ((circleMap (c_zBar (circleMap 0 ε₂ θ₃)) R_zBar θ₂) ^ (k₁ - 1) *
          R_reg z (circleMap (c_zBar (circleMap 0 ε₂ θ₃)) R_zBar θ₂) w (circleMap 0 ε₂ θ₃))
    have hHz_cont : Continuous Hz.uncurry := by
      have hc_pair : Continuous (fun q : ℝ × ℝ ↦
          circleMap (c_zBar (circleMap 0 ε₂ q.1)) R_zBar q.2) := by
        change Continuous (fun q : ℝ × ℝ ↦
          c_zBar (circleMap 0 ε₂ q.1) + R_zBar * Complex.exp (q.2 * Complex.I))
        fun_prop
      refine ((continuous_deriv_circleMap_indep 0 R_zBar).comp continuous_snd).mul
        (Continuous.mul ?_ ?_)
      · exact hc_pair.zpow₀ (k₁ - 1) fun q ↦ Or.inl
          (hzBar_ne _ (circleMap_mem_sphere 0 hε₂.le q.1) _
            (circleMap_mem_sphere _ hRzBar q.2))
      · exact hR_cont.comp_continuous
          (continuous_const.prodMk (hc_pair.prodMk
            ((continuous_circleMap 0 ε₂).comp continuous_fst)))
          fun q ↦ ⟨hz, circleMap_mem_sphere 0 hε₂.le q.1, circleMap_mem_sphere _ hRzBar q.2⟩
    have heq : (fun θ₃ : ℝ ↦ (circleMap 0 ε₂ θ₃) ^ (k₂ - 1) *
        contourResidue (c_zBar (circleMap 0 ε₂ θ₃)) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w (circleMap 0 ε₂ θ₃))) =
        (fun θ₃ : ℝ ↦ (circleMap 0 ε₂ θ₃) ^ (k₂ - 1) *
          (A * ∫ θ₂ in Icc 0 (2 * Real.pi), Hz θ₃ θ₂)) := by
      funext θ₃
      rw [contourResidue_def, circleIntegral_def_Icc]
      congr 2
      refine setIntegral_congr_fun measurableSet_Icc fun θ₂ _ ↦ ?_
      dsimp [Hz]; rw [deriv_circleMap, deriv_circleMap]
    rw [heq]
    exact (hwBar_pull_cont.mul (continuous_const.mul
      (continuous_parametric_integral_of_continuous hHz_cont isCompact_Icc))).intervalIntegrable
      0 (2 * Real.pi)
  have hci₃ : CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))) w R_z := by
    rw [circleIntegrable_def,
      show (fun θ₁ : ℝ ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg (circleMap w R_z θ₁) zBar w wBar))) =
        (fun θ₁ : ℝ ↦ A * ∫ θ₃ in Icc 0 (2 * Real.pi), G₃ θ₁ θ₃) from funext hI₃_eq]
    exact hI₃_cont.intervalIntegrable 0 (2 * Real.pi)
  refine ⟨hci₁, hci₂, hci₃, ?_⟩
  have hIcc_to_int : ∀ f : ℝ → ℂ,
      ∫ θ in Icc 0 (2 * Real.pi), f θ = ∫ θ in 0..2 * Real.pi, f θ := fun f ↦ by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hswap : ∀ (F : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) →
      (∫ θ₁ in 0..2 * Real.pi, ∫ θ₂ in 0..2 * Real.pi, F θ₁ θ₂) =
        ∫ θ₂ in 0..2 * Real.pi, ∫ θ₁ in 0..2 * Real.pi, F θ₁ θ₂ := fun F hF ↦
    intervalIntegral_intervalIntegral_swap
      ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hA_ne : A ≠ 0 := inv_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hstep1 :
      contourResidue w R_z (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))) =
      A * (A * ∫ θ₁ : ℝ in 0..2 * Real.pi,
        ∫ θ₃ : ℝ in 0..2 * Real.pi, deriv (circleMap w R_z) θ₁ * G₃ θ₁ θ₃) := by
    rw [contourResidue_def, circleIntegral]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    rw [smul_eq_mul, hI₃_eq θ₁, hIcc_to_int, mul_left_comm,
      ← intervalIntegral.integral_const_mul]
  rw [hstep1, hswap (fun θ₁ θ₃ ↦ deriv (circleMap w R_z) θ₁ * G₃ θ₁ θ₃)
    (((continuous_deriv_circleMap_indep w R_z).comp continuous_fst).mul hG₃_cont)]
  have hinner₃_zero : ∀ θ₃ : ℝ,
      (∫ θ₁ : ℝ in 0..2 * Real.pi, deriv (circleMap w R_z) θ₁ * G₃ θ₁ θ₃) = 0 := by
    intro θ₃
    have heq₁ : (fun θ₁ : ℝ ↦ deriv (circleMap w R_z) θ₁ * G₃ θ₁ θ₃) =
        (fun θ₁ : ℝ ↦ (deriv (circleMap 0 ε₂) θ₃ * (circleMap 0 ε₂ θ₃) ^ (k₂ - 1) * A) *
          ∫ θ₂ : ℝ in 0..2 * Real.pi, deriv (circleMap w R_z) θ₁ * G₂ (θ₁, θ₃) θ₂) := by
      funext θ₁; dsimp only [G₃]
      rw [hIcc_to_int, intervalIntegral.integral_const_mul]
      ring
    rw [heq₁, intervalIntegral.integral_const_mul,
      hswap (fun θ₁ θ₂ ↦ deriv (circleMap w R_z) θ₁ * G₂ (θ₁, θ₃) θ₂)
        (((continuous_deriv_circleMap_indep w R_z).comp continuous_fst).mul
          (hG₂_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)))]
    have hinner₂_zero : ∀ θ₂ : ℝ,
        (∫ θ₁ : ℝ in 0..2 * Real.pi, deriv (circleMap w R_z) θ₁ * G₂ (θ₁, θ₃) θ₂) = 0 := by
      intro θ₂
      let zBar₀ := circleMap (c_zBar (circleMap 0 ε₂ θ₃)) R_zBar θ₂
      let wBar₀ := circleMap 0 ε₂ θ₃
      have hcz_zero : contourResidue w R_z (fun z ↦ R_reg z zBar₀ w wBar₀) = 0 :=
        contourResidue_eq_zero_of_differentiableOn hRz
          (hR_holo wBar₀ (circleMap_mem_sphere 0 hε₂.le θ₃) zBar₀
            (circleMap_mem_sphere _ hRzBar θ₂))
      rw [contourResidue_def] at hcz_zero
      have hcirc_zero : (∮ z in C(w, R_z), R_reg z zBar₀ w wBar₀) = 0 :=
        (mul_eq_zero.mp hcz_zero).resolve_left hA_ne
      have heq₂ : (fun θ₁ : ℝ ↦ deriv (circleMap w R_z) θ₁ * G₂ (θ₁, θ₃) θ₂) =
          (fun θ₁ : ℝ ↦ (deriv (circleMap 0 R_zBar) θ₂ * zBar₀ ^ (k₁ - 1)) *
            (deriv (circleMap w R_z) θ₁ •
              R_reg (circleMap w R_z θ₁) zBar₀ w wBar₀)) := by
        funext θ₁; dsimp only [G₂, map3, zBar₀, wBar₀]; rw [smul_eq_mul]; ring
      rw [heq₂, intervalIntegral.integral_const_mul]
      change (deriv (circleMap 0 R_zBar) θ₂ * zBar₀ ^ (k₁ - 1)) *
          (∮ z in C(w, R_z), R_reg z zBar₀ w wBar₀) = 0
      rw [hcirc_zero, mul_zero]
    simp only [hinner₂_zero, intervalIntegral.integral_zero, mul_zero]
  simp only [hinner₃_zero, intervalIntegral.integral_zero, mul_zero]

end ContourAndFubiniEngine

end Papers.arxiv_2306_11693
