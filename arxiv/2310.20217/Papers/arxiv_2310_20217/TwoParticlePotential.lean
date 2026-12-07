module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_20217.TwoParticleToda

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Shift Classification of the Two-Particle Effective 1D Potential

Complete classification of the effective one-dimensional potential
$V(y) = \beta(1 - \cosh(y + y_0)) - \lambda y^2$ (`twoParticlePotential`, Section II, Eq. 9,
`toda.tex:248-253`) across all $\lambda > 0$, $\beta \in \mathbb{R}$, and arbitrary shift
$y_0 \in \mathbb{R}$:
1. `twoParticlePotential_single_well_general`: for $\beta \le -2\lambda$ and any
   $y_0 \in \mathbb{R}$, $V$ is strictly convex, is strictly decreasing on $(-\infty, y_*]$ and
   strictly increasing on $[y_*, +\infty)$, and admits a unique critical point $y_*$ (its unique
   local and strict global minimum, with $y_* = 0 \iff y_0 = 0$).
2. `twoParticlePotential_asymmetric_double_well`: for $-2\lambda < \beta < 0$ and
   $|y_0| < y_0^{\mathrm{crit}}(\lambda, \beta)$, $V$ has exactly three critical points
   $y_1 < y_2 < y_3$ forming two wells ($y_1, y_3$) separated by a barrier ($y_2$), asymmetric
   ($y_1 + y_3 \ne 0$) whenever $y_0 \ne 0$.
3. `twoParticlePotential_crit_shift_single_well`: at the threshold
   $|y_0| = y_0^{\mathrm{crit}}(\lambda, \beta)$ ($-2\lambda < \beta < 0$), the barrier and one
   well coalesce into a degenerate horizontal inflection point ($V' = V'' = 0$), leaving a unique
   strict global minimum $y_*$ with `StrictAntiOn` on $(-\infty, y_*]$ and `StrictMonoOn` on
   $[y_*, +\infty)$.
4. `twoParticlePotential_large_shift_single_well`: for $-2\lambda < \beta < 0$ and
   $|y_0| > y_0^{\mathrm{crit}}(\lambda, \beta)$, the tilted double well merges into a single-well
   potential with a unique critical point $y_*$, `StrictAntiOn` on $(-\infty, y_*]$ and
   `StrictMonoOn` on $[y_*, +\infty)$, and unique local and strict global minimum $y_*$.
5. `twoParticlePotential_beta_nonneg_strict_max`: for $\beta \ge 0$ and any $y_0 \in \mathbb{R}$,
   $V$ is strictly concave ($V'' < 0$ everywhere), has a unique critical point and strict global
   maximum $y_*$ ($y_* = 0 \iff y_0 = 0$ when $\beta > 0$, and $y_* = 0$ when $\beta = 0$), and has
   no local minimum anywhere on $\mathbb{R}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open Filter Topology

/-- Critical shift threshold $y_0^{\mathrm{crit}}(\lambda, \beta) =
\mathrm{arcosh}(2\lambda/(-\beta)) - \sqrt{1 - (-\beta/(2\lambda))^2}$ separating the
asymmetric double-well regime ($|y_0| < y_0^{\mathrm{crit}}$) from the tilted single-well
regime ($|y_0| > y_0^{\mathrm{crit}}$) when $-2\lambda < \beta < 0$. -/
@[expose] def twoParticleCritShift (lam beta : ℝ) : ℝ :=
  Real.log (2 * lam / (-beta) + Real.sqrt ((2 * lam / (-beta)) ^ 2 - 1)) -
    Real.sqrt (1 - (-beta / (2 * lam)) ^ 2)

private lemma sinh_ge_cubic {t : ℝ} (ht : 0 ≤ t) : t ^ 3 / 12 ≤ Real.sinh t := by
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
  have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfact3] at hsum
  have hexp_neg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hnonneg : 0 ≤ t + t ^ 2 / 2 := by positivity
  rw [Real.sinh_eq]
  linarith

private lemma tendsto_deriv_twoParticlePotential_atTop (lam beta y₀ : ℝ) (hbeta : beta < 0) :
    Tendsto (deriv (twoParticlePotential lam beta y₀)) atTop atTop := by
  set μ := -beta
  have hμ : 0 < μ := neg_pos.mpr hbeta
  have hfun : deriv (twoParticlePotential lam beta y₀) =
      fun y ↦ μ * Real.sinh (y + y₀) - 2 * lam * y := by
    ext y; rw [deriv_twoParticlePotential]
  rw [hfun]
  have hcub : Tendsto (fun y : ℝ ↦ (μ / 12) * (y + y₀) ^ 3 - 2 * lam * y) atTop atTop := by
    have hlead : Tendsto (fun y : ℝ ↦
        y ^ 3 * ((μ / 12) * (1 + y₀ / y) ^ 3 - 2 * lam / y ^ 2)) atTop atTop := by
      have h1 : Tendsto (fun y : ℝ ↦ 1 + y₀ / y) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h2 : Tendsto (fun y : ℝ ↦ (μ / 12) * (1 + y₀ / y) ^ 3 - 2 * lam / y ^ 2)
          atTop (𝓝 (μ / 12)) := by
        have h1' : Tendsto (fun y : ℝ ↦ (μ / 12) * (1 + y₀ / y) ^ 3) atTop (𝓝 (μ / 12)) := by
          simpa using tendsto_const_nhds.mul (h1.pow 3)
        have h2' : Tendsto (fun y : ℝ ↦ 2 * lam / y ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using h1'.sub h2'
      exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_mul_pos (by positivity) h2
    refine hlead.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne'
    field_simp [hy0]
  refine tendsto_atTop_mono' atTop ?_ hcub
  filter_upwards [eventually_ge_atTop (-y₀)] with y hy
  have hsc := sinh_ge_cubic (show 0 ≤ y + y₀ by linarith)
  linarith [mul_le_mul_of_nonneg_left hsc hμ.le]

private lemma tendsto_deriv_twoParticlePotential_atBot (lam beta y₀ : ℝ) (hbeta : beta < 0) :
    Tendsto (fun u ↦ deriv (twoParticlePotential lam beta y₀) (-u)) atTop atBot := by
  have hfun : (fun u ↦ deriv (twoParticlePotential lam beta y₀) (-u)) =
      fun u ↦ -deriv (twoParticlePotential lam beta (-y₀)) u := by
    ext u
    rw [deriv_twoParticlePotential, deriv_twoParticlePotential,
      show -u + y₀ = -(u + -y₀) by ring, Real.sinh_neg]
    ring
  rw [hfun]
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_deriv_twoParticlePotential_atTop lam beta (-y₀) hbeta)

private def critC (lam beta : ℝ) : ℝ :=
  Real.log (2 * lam / (-beta) + Real.sqrt ((2 * lam / (-beta)) ^ 2 - 1))

private lemma critShift_props (lam beta : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0) :
    0 < critC lam beta ∧
      Real.cosh (critC lam beta) = 2 * lam / (-beta) ∧
      Real.sinh (critC lam beta) = Real.sqrt ((2 * lam / (-beta)) ^ 2 - 1) ∧
      0 < twoParticleCritShift lam beta ∧
      ∀ y₀ : ℝ,
        deriv (twoParticlePotential lam beta y₀) (-y₀ - critC lam beta) =
          2 * lam * (y₀ + twoParticleCritShift lam beta) ∧
        deriv (twoParticlePotential lam beta y₀) (-y₀ + critC lam beta) =
          2 * lam * (y₀ - twoParticleCritShift lam beta) := by
  set μ := -beta
  have hμ : 0 < μ := neg_pos.mpr hbeta_high
  set r := 2 * lam / μ
  have hr : 1 < r := (one_lt_div hμ).mpr (by linarith)
  have hr_pos : 0 < r := by linarith
  set s := Real.sqrt (r ^ 2 - 1)
  have hs2 : s ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hprod : (r + s) * (r - s) = 1 := by
    linarith [show (r + s) * (r - s) = r ^ 2 - s ^ 2 by ring]
  have hc_def : critC lam beta = Real.log (r + s) := rfl
  have hc_pos : 0 < critC lam beta := by rw [hc_def]; exact Real.log_pos (by linarith)
  have hexp : Real.exp (critC lam beta) = r + s := by
    rw [hc_def]; exact Real.exp_log (by linarith)
  have hexpm : Real.exp (-critC lam beta) = r - s := by
    rw [Real.exp_neg, hexp]
    exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hcosh : Real.cosh (critC lam beta) = r := by rw [Real.cosh_eq, hexp, hexpm]; ring
  have hsinh : Real.sinh (critC lam beta) = s := by rw [Real.sinh_eq, hexp, hexpm]; ring
  have hsr : Real.sqrt (1 - (-beta / (2 * lam)) ^ 2) = s / r := by
    have hbr_lt : -beta / (2 * lam) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hbr_nn : 0 ≤ -beta / (2 * lam) := by positivity
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    have hinv : -beta / (2 * lam) = 1 / r := by
      dsimp [r, μ]; field_simp [hμ.ne', hlam.ne']
    rw [hinv]
    field_simp [hr_pos.ne']
    nlinarith [hs2]
  have hcrit_eq : twoParticleCritShift lam beta = critC lam beta - s / r := by
    rw [twoParticleCritShift, hc_def, hsr]
  have haux : StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    have hd2 : Differentiable ℝ (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) :=
      (differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hd2.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have hdt : HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x) (t * Real.sinh t) t :=
      (h1.sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    rw [hdt.deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hlt : Real.sinh (critC lam beta) < critC lam beta * Real.cosh (critC lam beta) := by
    have h0 := haux le_rfl hc_pos.le hc_pos
    simp only [zero_mul, Real.cosh_zero, Real.sinh_zero, sub_self] at h0
    linarith
  have hcrit_pos : 0 < twoParticleCritShift lam beta := by
    rw [hcrit_eq, sub_pos, div_lt_iff₀ hr_pos, ← hcosh, ← hsinh]
    exact hlt
  have hbr : -beta = 2 * lam / r := by
    dsimp [r, μ]; field_simp [hμ.ne']
  refine ⟨hc_pos, hcosh, hsinh, hcrit_pos, fun y₀ ↦ ⟨?_, ?_⟩⟩
  · rw [deriv_twoParticlePotential, show -y₀ - critC lam beta + y₀ = -critC lam beta by ring,
      Real.sinh_neg, hsinh, hcrit_eq, hbr]
    field_simp [hr_pos.ne']; ring
  · rw [deriv_twoParticlePotential, show -y₀ + critC lam beta + y₀ = critC lam beta by ring,
      hsinh, hcrit_eq, hbr]
    field_simp [hr_pos.ne']; ring

private lemma critC_deriv_piecewise (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0) :
    Differentiable ℝ (deriv (twoParticlePotential lam beta y₀)) ∧
    StrictMonoOn (deriv (twoParticlePotential lam beta y₀))
      (Set.Iic (-y₀ - critC lam beta)) ∧
    StrictAntiOn (deriv (twoParticlePotential lam beta y₀))
      (Set.Icc (-y₀ - critC lam beta) (-y₀ + critC lam beta)) ∧
    StrictMonoOn (deriv (twoParticlePotential lam beta y₀))
      (Set.Ici (-y₀ + critC lam beta)) := by
  set c := critC lam beta
  obtain ⟨hc_pos, hcosh, _, _, _⟩ := critShift_props lam beta hlam hbeta_low hbeta_high
  have hc_abs : |c| = c := abs_of_pos hc_pos
  have hV''_sign : ∀ y : ℝ,
      (y < -y₀ - c → 0 < deriv (deriv (twoParticlePotential lam beta y₀)) y) ∧
      (-y₀ - c < y → y < -y₀ + c → deriv (deriv (twoParticlePotential lam beta y₀)) y < 0) ∧
      (-y₀ + c < y → 0 < deriv (deriv (twoParticlePotential lam beta y₀)) y) := by
    intro y
    rw [deriv_deriv_twoParticlePotential]
    have hμ : 0 < -beta := neg_pos.mpr hbeta_high
    have hmul_r : (-beta) * (2 * lam / (-beta)) = 2 * lam := mul_div_cancel₀ (2 * lam) hμ.ne'
    refine ⟨fun hy ↦ ?_, fun hy1 hy2 ↦ ?_, fun hy ↦ ?_⟩
    · have hy0_neg : y + y₀ < 0 := by linarith
      have habs : |c| < |y + y₀| := by
        rw [hc_abs, abs_of_neg hy0_neg]
        linarith
      have hlt : Real.cosh c < Real.cosh (y + y₀) := Real.cosh_lt_cosh.mpr habs
      rw [hcosh] at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hμ]
    · have habs : |y + y₀| < |c| := by
        rw [hc_abs]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hlt : Real.cosh (y + y₀) < Real.cosh c := Real.cosh_lt_cosh.mpr habs
      rw [hcosh] at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hμ]
    · have hy0_pos : 0 < y + y₀ := by linarith
      have habs : |c| < |y + y₀| := by
        rw [hc_abs, abs_of_pos hy0_pos]
        linarith
      have hlt : Real.cosh c < Real.cosh (y + y₀) := Real.cosh_lt_cosh.mpr habs
      rw [hcosh] at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hμ]
  have hd_diff : Differentiable ℝ (deriv (twoParticlePotential lam beta y₀)) := fun y ↦
    (hasDerivAt_deriv_twoParticlePotential lam beta y₀ y).differentiableAt
  refine ⟨hd_diff,
    strictMonoOn_of_deriv_pos (convex_Iic _) hd_diff.continuous.continuousOn fun y hy ↦
      (hV''_sign y).1 (by rwa [interior_Iic] at hy),
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hd_diff.continuous.continuousOn fun y hy ↦
      (hV''_sign y).2.1 (by rw [interior_Icc] at hy; exact hy.1)
        (by rw [interior_Icc] at hy; exact hy.2),
    strictMonoOn_of_deriv_pos (convex_Ici _) hd_diff.continuous.continuousOn fun y hy ↦
      (hV''_sign y).2.2 (by rwa [interior_Ici] at hy)⟩

private lemma strictConvexOn_of_strictMono_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmono : StrictMono (deriv f)) : StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  wlog hlt : x < y generalizing x y a b
  · have hlt' : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    have hres := this y (Set.mem_univ y) x (Set.mem_univ x) hxy.symm b a hb ha (by linarith) hlt'
    rw [add_comm (a • x), add_comm (a • f x)]
    exact hres
  set z := a • x + b • y
  have hz_eq : z = a * x + b * y := by simp [z, smul_eq_mul]
  have hzx : z - x = b * (y - x) := by
    rw [hz_eq]
    calc a * x + b * y - x = (a + b - 1) * x + b * (y - x) := by ring
      _ = b * (y - x) := by rw [hab]; ring
  have hyz : y - z = a * (y - x) := by
    rw [hz_eq]
    calc y - (a * x + b * y) = (1 - a - b) * y + a * (y - x) := by ring
      _ = a * (y - x) := by rw [← hab]; ring
  have hxz : x < z := by nlinarith [mul_pos hb (sub_pos.mpr hlt)]
  have hzy : z < y := by nlinarith [mul_pos ha (sub_pos.mpr hlt)]
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_deriv_eq_slope f hxz hf.continuous.continuousOn
    (fun t _ ↦ (hf t).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_deriv_eq_slope f hzy hf.continuous.continuousOn
    (fun t _ ↦ (hf t).differentiableWithinAt)
  have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hd_lt : deriv f c₁ < deriv f c₂ := hmono hc₁₂
  have h1 : f z - f x = b * (y - x) * deriv f c₁ := by
    rw [hmv₁, hzx]
    field_simp [(by linarith : b * (y - x) ≠ 0)]
  have h2 : f y - f z = a * (y - x) * deriv f c₂ := by
    rw [hmv₂, hyz]
    field_simp [(by linarith : a * (y - x) ≠ 0)]
  have hmul : a * (f z - f x) < b * (f y - f z) := by
    rw [h1, h2]
    have hpos : 0 < a * b * (y - x) := by positivity
    nlinarith
  have hsum : (a + b) * f z < a * f x + b * f y := by linarith
  rw [hab, one_mul] at hsum
  simpa only [smul_eq_mul] using hsum

/-- General single-well classification ($\lambda > 0, \beta \le -2\lambda$, arbitrary shift
$y_0 \in \mathbb{R}$): $V$ is strictly convex, is strictly decreasing on $(-\infty, y_*]$ and
strictly increasing on $[y_*, +\infty)$, and admits a unique critical point $y_*$ (which is its
unique local and strict global minimum), with $y_* = 0$ if and only if $y_0 = 0$. -/
theorem twoParticlePotential_single_well_general (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta : beta ≤ -2 * lam) :
    StrictConvexOn ℝ Set.univ (twoParticlePotential lam beta y₀) ∧
    ∃! ystar : ℝ,
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ ystar < twoParticlePotential lam beta y₀ y) ∧
      (∀ y : ℝ, IsLocalMin (twoParticlePotential lam beta y₀) y → y = ystar) ∧
      (ystar = 0 ↔ y₀ = 0) := by
  have hbeta_neg : beta < 0 := by linarith
  have hV''_pos : ∀ y : ℝ, y ≠ -y₀ →
      0 < deriv (deriv (twoParticlePotential lam beta y₀)) y := by
    intro y hy
    rw [deriv_deriv_twoParticlePotential]
    have hc : 1 < Real.cosh (y + y₀) := Real.one_lt_cosh.mpr (by intro h; apply hy; linarith)
    nlinarith
  have hd_diff : Differentiable ℝ (deriv (twoParticlePotential lam beta y₀)) := fun y ↦
    (hasDerivAt_deriv_twoParticlePotential lam beta y₀ y).differentiableAt
  have hd_left : StrictMonoOn (deriv (twoParticlePotential lam beta y₀)) (Set.Iic (-y₀)) :=
    strictMonoOn_of_deriv_pos (convex_Iic (-y₀)) hd_diff.continuous.continuousOn fun y hy ↦
      hV''_pos y (by rw [interior_Iic] at hy; exact hy.ne)
  have hd_right : StrictMonoOn (deriv (twoParticlePotential lam beta y₀)) (Set.Ici (-y₀)) :=
    strictMonoOn_of_deriv_pos (convex_Ici (-y₀)) hd_diff.continuous.continuousOn fun y hy ↦
      hV''_pos y (by rw [interior_Ici] at hy; exact hy.ne')
  have hd_mono : StrictMono (deriv (twoParticlePotential lam beta y₀)) := by
    intro a b hab
    rcases le_or_gt b (-y₀) with hb | hb
    · exact hd_left (le_trans hab.le hb) hb hab
    · rcases le_or_gt a (-y₀) with ha | ha
      · exact lt_of_le_of_lt (hd_left.monotoneOn ha le_rfl ha)
          (hd_right le_rfl hb.le hb)
      · exact hd_right ha.le hb.le hab
  obtain ⟨L, hL⟩ := ((tendsto_deriv_twoParticlePotential_atBot lam beta y₀ hbeta_neg).eventually
    (eventually_lt_atBot 0)).exists
  obtain ⟨R, hR, hLR⟩ := (((tendsto_deriv_twoParticlePotential_atTop lam beta y₀ hbeta_neg
    ).eventually (eventually_gt_atTop 0)).and (eventually_gt_atTop (-L))).exists
  obtain ⟨ystar, _, hystar⟩ := intermediate_value_Ioo (show -L ≤ R by linarith)
    hd_diff.continuous.continuousOn ⟨hL, hR⟩
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta y₀) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta y₀ y).differentiableAt
  have hV_convex : StrictConvexOn ℝ Set.univ (twoParticlePotential lam beta y₀) :=
    strictConvexOn_of_strictMono_deriv hV_diff hd_mono
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) :=
    strictAntiOn_of_deriv_neg (convex_Iic ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Iic] at hy; rw [← hystar]; exact hd_mono hy
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) :=
    strictMonoOn_of_deriv_pos (convex_Ici ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy; rw [← hystar]; exact hd_mono hy
  have hcrit : ∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar :=
    fun y ↦ ⟨fun hy ↦ hd_mono.injective (hy.trans hystar.symm), fun hy ↦ hy ▸ hystar⟩
  refine ⟨hV_convex, ystar, ⟨hcrit, hV_dec, hV_inc, fun y hy ↦ ?_, fun y hmin ↦ ?_, ?_⟩,
    fun y' ⟨hy'crit, _⟩ ↦ (hcrit y').mp ((hy'crit y').mpr rfl)⟩
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_dec hlt.le le_rfl hlt
    · exact hV_inc le_rfl hgt.le hgt
  · exact (hcrit y).mp hmin.deriv_eq_zero
  · constructor
    · intro hy0
      have h0 : deriv (twoParticlePotential lam beta y₀) 0 = 0 := by rwa [hy0] at hystar
      rw [deriv_twoParticlePotential, zero_add, mul_zero, sub_zero] at h0
      have hsinh0 : Real.sinh y₀ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact h
      simpa using hsinh0
    · intro hy0
      subst hy0
      have h0 : deriv (twoParticlePotential lam beta 0) 0 = 0 := by
        simp [deriv_twoParticlePotential]
      exact hd_mono.injective (hystar.trans h0.symm)

/-- Asymmetric double-well classification ($\lambda > 0, -2\lambda < \beta < 0,
|y_0| < y_0^{\mathrm{crit}}(\lambda, \beta)$): the potential has exactly three critical points
$y_1 < y_2 < y_3$, where $y_1$ and $y_3$ are strict local minima separated by the local maximum
$y_2$, and the wells are asymmetric ($y_1 + y_3 \ne 0$) whenever $y_0 \ne 0$. -/
theorem twoParticlePotential_asymmetric_double_well (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0)
    (hy₀ : |y₀| < twoParticleCritShift lam beta) :
    ∃ y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔
        y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic y₁) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Icc y₁ y₂) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Icc y₂ y₃) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici y₃) ∧
      (y₀ ≠ 0 → y₁ + y₃ ≠ 0) := by
  set c := critC lam beta
  obtain ⟨hc_pos, hcosh, _, _, hderiv⟩ := critShift_props lam beta hlam hbeta_low hbeta_high
  obtain ⟨hdL_eq, hdR_eq⟩ := hderiv y₀
  obtain ⟨hy₀_low, hy₀_high⟩ := abs_lt.mp hy₀
  have hdL_pos : 0 < deriv (twoParticlePotential lam beta y₀) (-y₀ - c) := by
    rw [hdL_eq]; nlinarith
  have hdR_neg : deriv (twoParticlePotential lam beta y₀) (-y₀ + c) < 0 := by
    rw [hdR_eq]; nlinarith
  obtain ⟨hd_diff, hd_left, hd_mid, hd_right⟩ :=
    critC_deriv_piecewise lam beta y₀ hlam hbeta_low hbeta_high
  obtain ⟨U, hU_neg, hU_gt⟩ :=
    ((tendsto_deriv_twoParticlePotential_atBot lam beta y₀ hbeta_high).eventually
      (eventually_lt_atBot 0) |>.and (eventually_gt_atTop (y₀ + c))).exists
  obtain ⟨R, hR_pos, hR_gt⟩ :=
    ((tendsto_deriv_twoParticlePotential_atTop lam beta y₀ hbeta_high).eventually
      (eventually_gt_atTop 0) |>.and (eventually_gt_atTop (-y₀ + c))).exists
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Ioo (show -U ≤ -y₀ - c by linarith)
    hd_diff.continuous.continuousOn ⟨hU_neg, hdL_pos⟩
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Ioo' (show -y₀ - c ≤ -y₀ + c by linarith)
    hd_diff.continuous.continuousOn ⟨hdR_neg, hdL_pos⟩
  obtain ⟨y₃, hy₃_mem, hy₃_eq⟩ := intermediate_value_Ioo (show -y₀ + c ≤ R by linarith)
    hd_diff.continuous.continuousOn ⟨hdR_neg, hR_pos⟩
  have hy₁_lt : y₁ < -y₀ - c := hy₁_mem.2
  have hy₂_mem' : -y₀ - c < y₂ ∧ y₂ < -y₀ + c := ⟨hy₂_mem.1, hy₂_mem.2⟩
  have hy₃_gt : -y₀ + c < y₃ := hy₃_mem.1
  have hsign : ∀ y : ℝ,
      (y < y₁ → deriv (twoParticlePotential lam beta y₀) y < 0) ∧
      (y₁ < y → y < y₂ → 0 < deriv (twoParticlePotential lam beta y₀) y) ∧
      (y₂ < y → y < y₃ → deriv (twoParticlePotential lam beta y₀) y < 0) ∧
      (y₃ < y → 0 < deriv (twoParticlePotential lam beta y₀) y) := by
    intro y
    refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩
    · rw [← hy₁_eq]; exact hd_left (lt_trans h hy₁_lt).le hy₁_lt.le h
    · rcases le_or_gt y (-y₀ - c) with hy | hy
      · rw [← hy₁_eq]; exact hd_left hy₁_lt.le hy h1
      · rw [← hy₂_eq]; exact hd_mid ⟨hy.le, by linarith⟩ ⟨hy₂_mem'.1.le, hy₂_mem'.2.le⟩ h2
    · rcases le_or_gt y (-y₀ + c) with hy | hy
      · rw [← hy₂_eq]; exact hd_mid ⟨hy₂_mem'.1.le, hy₂_mem'.2.le⟩ ⟨by linarith, hy⟩ h1
      · rw [← hy₃_eq]; exact hd_right hy.le hy₃_gt.le h2
    · rw [← hy₃_eq]; exact hd_right hy₃_gt.le (lt_trans hy₃_gt h).le h
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta y₀) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta y₀ y).differentiableAt
  refine ⟨y₁, y₂, y₃, by linarith, by linarith, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy y y₁ with h1 | rfl | h1
    · exact False.elim ((hsign y).1 h1 |>.ne hy)
    · left; rfl
    · rcases lt_trichotomy y y₂ with h2 | rfl | h2
      · exact False.elim ((hsign y).2.1 h1 h2 |>.ne' hy)
      · right; left; rfl
      · rcases lt_trichotomy y y₃ with h3 | rfl | h3
        · exact False.elim ((hsign y).2.2.1 h2 h3 |>.ne hy)
        · right; right; rfl
        · exact False.elim ((hsign y).2.2.2 h3 |>.ne' hy)
  · rintro (rfl | rfl | rfl) <;> assumption
  · exact strictAntiOn_of_deriv_neg (convex_Iic y₁) hV_diff.continuous.continuousOn fun y hy ↦
      (hsign y).1 (by rwa [interior_Iic] at hy)
  · exact strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂) hV_diff.continuous.continuousOn fun y hy ↦
      (hsign y).2.1 (by rw [interior_Icc] at hy; exact hy.1)
        (by rw [interior_Icc] at hy; exact hy.2)
  · exact strictAntiOn_of_deriv_neg (convex_Icc y₂ y₃) hV_diff.continuous.continuousOn fun y hy ↦
      (hsign y).2.2.1 (by rw [interior_Icc] at hy; exact hy.1)
        (by rw [interior_Icc] at hy; exact hy.2)
  · exact strictMonoOn_of_deriv_pos (convex_Ici y₃) hV_diff.continuous.continuousOn fun y hy ↦
      (hsign y).2.2.2 (by rwa [interior_Ici] at hy)
  · intro hy₀_ne hsum
    have hy₃_eq' : y₃ = -y₁ := by linarith
    rw [hy₃_eq', deriv_twoParticlePotential] at hy₃_eq
    rw [deriv_twoParticlePotential] at hy₁_eq
    have hadd : -beta * (Real.sinh (y₁ + y₀) + Real.sinh (-y₁ + y₀)) = 0 := by linarith
    have hsinh_sum : Real.sinh (y₁ + y₀) + Real.sinh (-y₁ + y₀) =
        2 * Real.sinh y₀ * Real.cosh y₁ := by
      rw [Real.sinh_add, Real.sinh_add, Real.sinh_neg, Real.cosh_neg]; ring
    rw [hsinh_sum] at hadd
    have hsinh0 : Real.sinh y₀ = 0 := by
      have hcosh1 : 0 < Real.cosh y₁ := Real.cosh_pos y₁
      have hμ : 0 < -beta := neg_pos.mpr hbeta_high
      have hprod0 : (-beta * (2 * Real.cosh y₁)) * Real.sinh y₀ = 0 := by linarith
      exact (mul_eq_zero.mp hprod0).resolve_left (by positivity)
    exact hy₀_ne (by simpa using hsinh0)

private lemma large_shift_single_well_pos (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0)
    (hy₀ : twoParticleCritShift lam beta < y₀) :
    ∃! ystar : ℝ,
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ ystar < twoParticlePotential lam beta y₀ y) ∧
      (∀ y : ℝ, IsLocalMin (twoParticlePotential lam beta y₀) y → y = ystar) := by
  set c := critC lam beta
  obtain ⟨hc_pos, hcosh, _, _, hderiv⟩ := critShift_props lam beta hlam hbeta_low hbeta_high
  obtain ⟨hdL_eq, hdR_eq⟩ := hderiv y₀
  have hdL_pos : 0 < deriv (twoParticlePotential lam beta y₀) (-y₀ - c) := by
    rw [hdL_eq]; nlinarith
  have hdR_pos : 0 < deriv (twoParticlePotential lam beta y₀) (-y₀ + c) := by
    rw [hdR_eq]; nlinarith
  obtain ⟨hd_diff, hd_left, hd_mid, hd_right⟩ :=
    critC_deriv_piecewise lam beta y₀ hlam hbeta_low hbeta_high
  have hd_ge_pos : ∀ y : ℝ, -y₀ - c ≤ y → 0 < deriv (twoParticlePotential lam beta y₀) y := by
    intro y hy
    rcases le_or_gt y (-y₀ + c) with hyR | hyR
    · exact lt_of_lt_of_le hdR_pos (hd_mid.antitoneOn ⟨hy, hyR⟩ ⟨by linarith, le_rfl⟩ hyR)
    · exact lt_trans hdR_pos (hd_right le_rfl hyR.le hyR)
  obtain ⟨U, hU_neg, hU_gt⟩ :=
    ((tendsto_deriv_twoParticlePotential_atBot lam beta y₀ hbeta_high).eventually
      (eventually_lt_atBot 0) |>.and (eventually_gt_atTop (y₀ + c))).exists
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ := intermediate_value_Ioo (show -U ≤ -y₀ - c by linarith)
    hd_diff.continuous.continuousOn ⟨hU_neg, hdL_pos⟩
  have hystar_lt : ystar < -y₀ - c := hystar_mem.2
  have hd_sign : ∀ y : ℝ,
      (y < ystar → deriv (twoParticlePotential lam beta y₀) y < 0) ∧
      (ystar < y → 0 < deriv (twoParticlePotential lam beta y₀) y) := by
    intro y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hystar_eq]; exact hd_left (lt_trans h hystar_lt).le hystar_lt.le h
    · rcases le_or_gt (-y₀ - c) y with hyL | hyL
      · exact hd_ge_pos y hyL
      · rw [← hystar_eq]; exact hd_left hystar_lt.le hyL.le h
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta y₀) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta y₀ y).differentiableAt
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) :=
    strictAntiOn_of_deriv_neg (convex_Iic _) hV_diff.continuous.continuousOn fun y hy ↦
      (hd_sign y).1 (by rwa [interior_Iic] at hy)
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hV_diff.continuous.continuousOn fun y hy ↦
      (hd_sign y).2 (by rwa [interior_Ici] at hy)
  have hcrit : ∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hystar_eq⟩
    rcases lt_trichotomy y ystar with hlt | rfl | hgt
    · exact False.elim ((hd_sign y).1 hlt |>.ne hy)
    · rfl
    · exact False.elim ((hd_sign y).2 hgt |>.ne' hy)
  refine ⟨ystar, ⟨hcrit, hV_dec, hV_inc, fun y hy ↦ ?_, fun y hmin ↦ ?_⟩,
    fun y' ⟨hy'crit, _⟩ ↦ (hcrit y').mp ((hy'crit y').mpr rfl)⟩
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_dec hlt.le le_rfl hlt
    · exact hV_inc le_rfl hgt.le hgt
  · exact (hcrit y).mp hmin.deriv_eq_zero

/-- Large-shift single-well theorem ($\lambda > 0, -2\lambda < \beta < 0,
|y_0| > y_0^{\mathrm{crit}}(\lambda, \beta)$): for every shift exceeding the critical threshold,
the tilted double well merges into a single-well potential with a unique critical point $y_*$,
is strictly decreasing on $(-\infty, y_*]$ and strictly increasing on $[y_*, +\infty)$, and admits
$y_*$ as its unique local and strict global minimum (generalizing
`twoParticlePotential_large_shift_single_min` to all parameters). -/
theorem twoParticlePotential_large_shift_single_well (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0)
    (hy₀ : twoParticleCritShift lam beta < |y₀|) :
    ∃! ystar : ℝ,
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ ystar < twoParticlePotential lam beta y₀ y) ∧
      (∀ y : ℝ, IsLocalMin (twoParticlePotential lam beta y₀) y → y = ystar) := by
  rcases le_or_gt 0 y₀ with hy_nonneg | hy_neg
  · rw [abs_of_nonneg hy_nonneg] at hy₀
    exact large_shift_single_well_pos lam beta y₀ hlam hbeta_low hbeta_high hy₀
  · rw [abs_of_neg hy_neg] at hy₀
    obtain ⟨ystar', ⟨hcrit', hdec', hinc', hmin', _⟩, _⟩ :=
      large_shift_single_well_pos lam beta (-y₀) hlam hbeta_low hbeta_high hy₀
    have hV_refl : ∀ y : ℝ,
        twoParticlePotential lam beta y₀ y = twoParticlePotential lam beta (-y₀) (-y) := by
      intro y
      rw [twoParticlePotential_apply, twoParticlePotential_apply,
        show -y + -y₀ = -(y + y₀) by ring, Real.cosh_neg]
      ring
    have hd_refl : ∀ y : ℝ,
        deriv (twoParticlePotential lam beta y₀) y =
          -deriv (twoParticlePotential lam beta (-y₀)) (-y) := by
      intro y
      rw [deriv_twoParticlePotential, deriv_twoParticlePotential,
        show -y + -y₀ = -(y + y₀) by ring, Real.sinh_neg]
      ring
    have hcrit : ∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = -ystar' := by
      intro y
      rw [hd_refl, neg_eq_zero, hcrit']
      constructor <;> intro h <;> linarith
    refine ⟨-ystar', ⟨hcrit, ?_, ?_, fun y hy ↦ ?_, fun y hmin ↦ ?_⟩,
      fun y' ⟨hy'crit, _⟩ ↦ (hcrit y').mp ((hy'crit y').mpr rfl)⟩
    · intro a ha b hb hab
      rw [hV_refl a, hV_refl b]
      exact hinc' (show ystar' ≤ -b by linarith [Set.mem_Iic.mp hb])
        (show ystar' ≤ -a by linarith [Set.mem_Iic.mp ha]) (by linarith)
    · intro a ha b hb hab
      rw [hV_refl a, hV_refl b]
      exact hdec' (show -b ≤ ystar' by linarith [Set.mem_Ici.mp hb])
        (show -a ≤ ystar' by linarith [Set.mem_Ici.mp ha]) (by linarith)
    · rw [hV_refl (-ystar'), hV_refl y, neg_neg]
      exact hmin' (-y) (fun h ↦ hy (by linarith))
    · exact (hcrit y).mp hmin.deriv_eq_zero

private lemma crit_shift_single_well_pos (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0)
    (hy₀ : y₀ = twoParticleCritShift lam beta) :
    ∃ ystar yinfl : ℝ,
      ystar ≠ yinfl ∧
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar ∨ y = yinfl) ∧
      deriv (deriv (twoParticlePotential lam beta y₀)) yinfl = 0 ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ ystar < twoParticlePotential lam beta y₀ y) := by
  set c := critC lam beta
  obtain ⟨hc_pos, hcosh, _, hcrit_pos, hderiv⟩ := critShift_props lam beta hlam hbeta_low hbeta_high
  obtain ⟨hdL_eq, hdR_eq⟩ := hderiv y₀
  have hdL_pos : 0 < deriv (twoParticlePotential lam beta y₀) (-y₀ - c) := by
    rw [hdL_eq, hy₀]; nlinarith
  have hdR_zero : deriv (twoParticlePotential lam beta y₀) (-y₀ + c) = 0 := by
    rw [hdR_eq, hy₀, sub_self, mul_zero]
  obtain ⟨hd_diff, hd_left, hd_mid, hd_right⟩ :=
    critC_deriv_piecewise lam beta y₀ hlam hbeta_low hbeta_high
  have hV''_infl : deriv (deriv (twoParticlePotential lam beta y₀)) (-y₀ + c) = 0 := by
    rw [deriv_deriv_twoParticlePotential, show (-y₀ + c) + y₀ = c by ring, hcosh]
    field_simp [hbeta_high.ne]; ring
  obtain ⟨U, hU_neg, hU_gt⟩ :=
    ((tendsto_deriv_twoParticlePotential_atBot lam beta y₀ hbeta_high).eventually
      (eventually_lt_atBot 0) |>.and (eventually_gt_atTop (y₀ + c))).exists
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ := intermediate_value_Ioo (show -U ≤ -y₀ - c by linarith)
    hd_diff.continuous.continuousOn ⟨hU_neg, hdL_pos⟩
  have hystar_lt : ystar < -y₀ - c := hystar_mem.2
  have hd_sign : ∀ y : ℝ,
      (y < ystar → deriv (twoParticlePotential lam beta y₀) y < 0) ∧
      (ystar < y → y ≠ -y₀ + c → 0 < deriv (twoParticlePotential lam beta y₀) y) := by
    intro y
    refine ⟨fun h ↦ ?_, fun h hne ↦ ?_⟩
    · rw [← hystar_eq]; exact hd_left (lt_trans h hystar_lt).le hystar_lt.le h
    · rcases le_or_gt y (-y₀ - c) with hyL | hyL
      · rw [← hystar_eq]; exact hd_left hystar_lt.le hyL h
      · rcases lt_or_gt_of_ne hne with hyR | hyR
        · rw [← hdR_zero]
          exact hd_mid ⟨hyL.le, hyR.le⟩ ⟨by linarith, le_rfl⟩ hyR
        · rw [← hdR_zero]
          exact hd_right le_rfl hyR.le hyR
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta y₀) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta y₀ y).differentiableAt
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) :=
    strictAntiOn_of_deriv_neg (convex_Iic _) hV_diff.continuous.continuousOn fun y hy ↦
      (hd_sign y).1 (by rwa [interior_Iic] at hy)
  have hV_inc1 : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Icc ystar (-y₀ + c)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (hd_sign y).2 hy.1 hy.2.ne
  have hV_inc2 : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici (-y₀ + c)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hV_diff.continuous.continuousOn fun y hy ↦ by
      simp only [interior_Ici, Set.mem_Ioi] at hy
      exact (hd_sign y).2 (by linarith [hc_pos, hystar_lt]) hy.ne'
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) := by
    intro a ha b hb hab
    rcases le_or_gt b (-y₀ + c) with hb_le | hb_gt
    · exact hV_inc1 ⟨ha, by linarith⟩ ⟨hb, hb_le⟩ hab
    · rcases le_or_gt (-y₀ + c) a with ha_ge | ha_lt
      · exact hV_inc2 ha_ge (le_trans ha_ge hab.le) hab
      · exact lt_trans (hV_inc1 ⟨ha, ha_lt.le⟩ ⟨by linarith, le_rfl⟩ ha_lt)
          (hV_inc2 le_rfl hb_gt.le hb_gt)
  refine ⟨ystar, -y₀ + c, by linarith, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩,
    hV''_infl, hV_dec, hV_inc, fun y hy ↦ ?_⟩
  · rcases lt_trichotomy y ystar with hlt | rfl | hgt
    · exact False.elim ((hd_sign y).1 hlt |>.ne hy)
    · left; rfl
    · rcases eq_or_ne y (-y₀ + c) with rfl | hne2
      · right; rfl
      · exact False.elim ((hd_sign y).2 hgt hne2 |>.ne' hy)
  · rintro (rfl | rfl)
    · exact hystar_eq
    · exact hdR_zero
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_dec hlt.le le_rfl hlt
    · exact hV_inc le_rfl hgt.le hgt

/-- Threshold single-well classification ($\lambda > 0, -2\lambda < \beta < 0,
|y_0| = y_0^{\mathrm{crit}}(\lambda, \beta)$): at the saddle-node boundary, the barrier and one
well coalesce into a degenerate horizontal inflection point `yinfl` ($V'(y_{\mathrm{infl}}) =
V''(y_{\mathrm{infl}}) = 0$), leaving a unique strict global minimum $y_*$ with strict
monotonicity on $(-\infty, y_*]$ and $[y_*, +\infty)$. -/
theorem twoParticlePotential_crit_shift_single_well (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0)
    (hy₀ : |y₀| = twoParticleCritShift lam beta) :
    ∃ ystar yinfl : ℝ,
      ystar ≠ yinfl ∧
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar ∨ y = yinfl) ∧
      deriv (deriv (twoParticlePotential lam beta y₀)) yinfl = 0 ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ ystar < twoParticlePotential lam beta y₀ y) := by
  obtain ⟨_, _, _, hcrit_pos, _⟩ := critShift_props lam beta hlam hbeta_low hbeta_high
  rcases abs_eq hcrit_pos.le |>.mp hy₀ with hpos | hneg
  · exact crit_shift_single_well_pos lam beta y₀ hlam hbeta_low hbeta_high hpos
  · obtain ⟨ystar', yinfl', hne, hroots, hinfl, hdec, hinc, hmin⟩ :=
      crit_shift_single_well_pos lam beta (-y₀) hlam hbeta_low hbeta_high (by linarith)
    have hV_refl : ∀ y : ℝ,
        twoParticlePotential lam beta y₀ y = twoParticlePotential lam beta (-y₀) (-y) := by
      intro y
      rw [twoParticlePotential_apply, twoParticlePotential_apply,
        show -y + -y₀ = -(y + y₀) by ring, Real.cosh_neg]
      ring
    have hd_refl : ∀ y : ℝ,
        deriv (twoParticlePotential lam beta y₀) y =
          -deriv (twoParticlePotential lam beta (-y₀)) (-y) := by
      intro y
      rw [deriv_twoParticlePotential, deriv_twoParticlePotential,
        show -y + -y₀ = -(y + y₀) by ring, Real.sinh_neg]
      ring
    have hdd_refl : ∀ y : ℝ,
        deriv (deriv (twoParticlePotential lam beta y₀)) y =
          deriv (deriv (twoParticlePotential lam beta (-y₀))) (-y) := by
      intro y
      rw [deriv_deriv_twoParticlePotential, deriv_deriv_twoParticlePotential,
        show -y + -y₀ = -(y + y₀) by ring, Real.cosh_neg]
    refine ⟨-ystar', -yinfl', fun h ↦ hne (by linarith), fun y ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd_refl, neg_eq_zero, hroots]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    · rwa [hdd_refl, neg_neg]
    · intro a ha b hb hab
      rw [hV_refl a, hV_refl b]
      exact hinc (show ystar' ≤ -b by linarith [Set.mem_Iic.mp hb])
        (show ystar' ≤ -a by linarith [Set.mem_Iic.mp ha]) (by linarith)
    · intro a ha b hb hab
      rw [hV_refl a, hV_refl b]
      exact hdec (show -b ≤ ystar' by linarith [Set.mem_Ici.mp hb])
        (show -a ≤ ystar' by linarith [Set.mem_Ici.mp ha]) (by linarith)
    · intro y hy
      rw [hV_refl (-ystar'), hV_refl y, neg_neg]
      exact hmin (-y) (fun h ↦ hy (by linarith))

/-- General $\beta \ge 0$ classification ($\lambda > 0, \beta \ge 0$, arbitrary shift
$y_0 \in \mathbb{R}$): $V$ is strictly concave ($V'' < 0$ everywhere), has a unique critical point
$y_*$ (which is its strict global maximum, with $y_* = 0 \iff y_0 = 0$ when $\beta > 0$ and
$y_* = 0$ when $\beta = 0$), and admits no local minimum anywhere on $\mathbb{R}$. -/
theorem twoParticlePotential_beta_nonneg_strict_max (lam beta y₀ : ℝ) (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) :
    (∀ y : ℝ, deriv (deriv (twoParticlePotential lam beta y₀)) y < 0) ∧
    StrictConcaveOn ℝ Set.univ (twoParticlePotential lam beta y₀) ∧
    ∃! ystar : ℝ,
      (∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar) ∧
      StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) ∧
      StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential lam beta y₀ y < twoParticlePotential lam beta y₀ ystar) ∧
      (∀ y : ℝ, ¬ IsLocalMin (twoParticlePotential lam beta y₀) y) ∧
      (0 < beta → (ystar = 0 ↔ y₀ = 0)) ∧
      (beta = 0 → ystar = 0) := by
  have hV''_neg : ∀ y : ℝ, deriv (deriv (twoParticlePotential lam beta y₀)) y < 0 := by
    intro y
    rw [deriv_deriv_twoParticlePotential]
    have hcosh : 0 ≤ beta * Real.cosh (y + y₀) :=
      mul_nonneg hbeta (Real.cosh_pos _).le
    linarith
  have hd_diff : Differentiable ℝ (deriv (twoParticlePotential lam beta y₀)) := fun y ↦
    (hasDerivAt_deriv_twoParticlePotential lam beta y₀ y).differentiableAt
  have hd_anti : StrictAnti (deriv (twoParticlePotential lam beta y₀)) := fun a b hab ↦
    strictAntiOn_of_deriv_neg convex_univ hd_diff.continuous.continuousOn (fun y _ ↦ hV''_neg y)
      (Set.mem_univ a) (Set.mem_univ b) hab
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta y₀) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta y₀ y).differentiableAt
  have hV_concave : StrictConcaveOn ℝ Set.univ (twoParticlePotential lam beta y₀) := by
    have hneg_diff : Differentiable ℝ (fun y ↦ -twoParticlePotential lam beta y₀ y) := hV_diff.neg
    have hneg_deriv : ∀ y : ℝ, deriv (fun y ↦ -twoParticlePotential lam beta y₀ y) y =
        -deriv (twoParticlePotential lam beta y₀) y := fun y ↦
      (hV_diff y).hasDerivAt.neg.deriv
    have hneg_mono : StrictMono (deriv (fun y ↦ -twoParticlePotential lam beta y₀ y)) := by
      intro a b hab
      rw [hneg_deriv, hneg_deriv]
      exact neg_lt_neg (hd_anti hab)
    have hconv := strictConvexOn_of_strictMono_deriv hneg_diff hneg_mono
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := hconv.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    linarith
  set L := min (-1 : ℝ) (-y₀)
  set R := max (1 : ℝ) (-y₀)
  have hLR : L ≤ R := le_trans (min_le_left _ _) (le_trans (by norm_num) (le_max_left _ _))
  have hdL_pos : 0 < deriv (twoParticlePotential lam beta y₀) L := by
    rw [deriv_twoParticlePotential]
    have hLy : L + y₀ ≤ 0 := by linarith [min_le_right (-1 : ℝ) (-y₀)]
    have hsinh : Real.sinh (L + y₀) ≤ 0 := Real.sinh_nonpos_iff.mpr hLy
    have hmul : 0 ≤ -beta * Real.sinh (L + y₀) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hbeta) hsinh
    have hL1 : L ≤ -1 := min_le_left _ _
    nlinarith
  have hdR_neg : deriv (twoParticlePotential lam beta y₀) R < 0 := by
    rw [deriv_twoParticlePotential]
    have hRy : 0 ≤ R + y₀ := by linarith [le_max_right (1 : ℝ) (-y₀)]
    have hsinh : 0 ≤ Real.sinh (R + y₀) := Real.sinh_nonneg_iff.mpr hRy
    have hmul : -beta * Real.sinh (R + y₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbeta) hsinh
    have hR1 : 1 ≤ R := le_max_left _ _
    nlinarith
  obtain ⟨ystar, _, hystar⟩ := intermediate_value_Ioo' hLR
    hd_diff.continuous.continuousOn ⟨hdR_neg, hdL_pos⟩
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta y₀) (Set.Iic ystar) :=
    strictMonoOn_of_deriv_pos (convex_Iic ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Iic] at hy
      rw [← hystar]
      exact hd_anti hy
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta y₀) (Set.Ici ystar) :=
    strictAntiOn_of_deriv_neg (convex_Ici ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy
      rw [← hystar]
      exact hd_anti hy
  have hcrit : ∀ y : ℝ, deriv (twoParticlePotential lam beta y₀) y = 0 ↔ y = ystar :=
    fun y ↦ ⟨fun hy ↦ hd_anti.injective (hy.trans hystar.symm), fun hy ↦ hy ▸ hystar⟩
  refine ⟨hV''_neg, hV_concave, ystar,
    ⟨hcrit, hV_inc, hV_dec, fun y hy ↦ ?_, fun y hmin ↦ ?_, fun hbeta_pos ↦ ?_, fun hbeta0 ↦ ?_⟩,
    fun y' ⟨hy'crit, _⟩ ↦ (hcrit y').mp ((hy'crit y').mpr rfl)⟩
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_inc hlt.le le_rfl hlt
    · exact hV_dec le_rfl hgt.le hgt
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
    rcases le_or_gt y ystar with hy_le | hy_gt
    · let z := y - ε / 2
      have hdist : dist z y < ε := by
        rw [Real.dist_eq, show z - y = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      have hle := hball hdist
      have hzy : z < y := sub_lt_self y (half_pos hε)
      have hlt : twoParticlePotential lam beta y₀ z < twoParticlePotential lam beta y₀ y :=
        hV_inc (le_trans hzy.le hy_le) hy_le hzy
      linarith
    · let z := y + ε / 2
      have hdist : dist z y < ε := by
        rw [Real.dist_eq, show z - y = ε / 2 by ring, abs_of_pos (half_pos hε)]
        linarith
      have hle := hball hdist
      have hyz : y < z := lt_add_of_pos_right y (half_pos hε)
      have hlt : twoParticlePotential lam beta y₀ z < twoParticlePotential lam beta y₀ y :=
        hV_dec hy_gt.le (le_trans hy_gt.le hyz.le) hyz
      linarith
  · constructor
    · intro hy0
      have h0 : deriv (twoParticlePotential lam beta y₀) 0 = 0 := by rwa [hy0] at hystar
      rw [deriv_twoParticlePotential, zero_add, mul_zero, sub_zero] at h0
      have hsinh0 : Real.sinh y₀ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact h
      simpa using hsinh0
    · intro hy0
      subst hy0
      have h0 : deriv (twoParticlePotential lam beta 0) 0 = 0 := by
        simp [deriv_twoParticlePotential]
      exact hd_anti.injective (hystar.trans h0.symm)
  · subst hbeta0
    have h0 : deriv (twoParticlePotential lam 0 y₀) 0 = 0 := by
      simp [deriv_twoParticlePotential]
    exact hd_anti.injective (hystar.trans h0.symm)

end Papers.arxiv_2310_20217

end
