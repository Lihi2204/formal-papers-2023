module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevhen Zolotavkin, Yurii Baryshev, Vitalii
   Lukichov, Jannik Mähn, Stefan Köpsell, "Improving unlinkability in C-ITS: a methodology for
   optimal obfuscation", arXiv:2301.04130 (v1), https://arxiv.org/abs/2301.04130, DOI:
   https://doi.org/10.6084/m9.figshare.21830418. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04130.EntropyTradeoff

/-!
# Multi-Step Optimal Distortion Allocation (`eqn:opt_req`)

Formalizes Section 4.4 of Zolotavkin, Baryshev, Lukichov, Mähn, and
Köpsell (`arXiv:2301.04130v1`), establishing:
- normalized distortion parameter $\kappa_i = 4\tilde{D}_i / \Delta_i^2$, capped posterior
  $\nu_i = \min\{\varphi, 0.5 - \sqrt{0.25 - 0.25\kappa_i}\}$, and marginal entropy utility
  $\frac{\partial \mathcal{H}_{\mathrm{r},i}}{\partial \tilde{D}_i} =
  \frac{1}{\Delta_i^2 \sqrt{1 - \kappa_i}}\log\!\left(\frac{1 + \sqrt{1 - \kappa_i}}
  {1 - \sqrt{1 - \kappa_i}}\right)$ (`stepNuOfKappa`, `stepMaxminEntropyOfKappa`,
  `marginalEntropyUtility`, `capMarginalSlope`, `hasDerivAt_stepMaxminEntropy_budget`);
- global KKT / Lagrange-multiplier optimality (`kkt_global_optimal_allocation`), existence of
  optimal KKT allocations and multipliers (`exists_kkt_optimal_allocation`), and an explicit
  non-degenerate active-interior witness (`kkt_optimal_allocation_nondegenerate_witness`).

## Main declarations

- `stepNuOfKappa`, `stepMaxminEntropyOfKappa`, `stepMaxminEntropyBitsOfKappa`,
  `marginalEntropyUtility`, `capMarginalSlope`, `hasDerivAt_stepMaxminEntropy_budget`
- `kkt_global_optimal_allocation`, `kkt_global_optimal_allocation_kappa`,
  `exists_kkt_optimal_allocation`, `kkt_optimal_allocation_nondegenerate_witness`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`, Section 4.4):
- Section 4.4: `stepNuOfKappa`, `stepMaxminEntropyOfKappa`,
  `stepMaxminEntropyBitsOfKappa`, `marginalEntropyUtility`, `capMarginalSlope`,
  `hasDerivAt_stepMaxminEntropy_budget`, `kkt_global_optimal_allocation`,
  `kkt_global_optimal_allocation_kappa`, `exists_kkt_optimal_allocation`,
  `kkt_optimal_allocation_nondegenerate_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### Normalized Step Budget $\kappa_i$ and Marginal Utility (`eqn:opt_req`) -/

section MultiStepAllocation

/-- Effective minor posterior $\nu_i = \min\{\varphi, 0.5 - \sqrt{0.25 - 0.25\kappa_i}\}$ as a
function of the normalized distortion parameter $\kappa_i = 4\tilde{D}_i / \Delta_i^2 \in [0, 1]$,
matching Section 4.4 (`Main.tex:594`). -/
def stepNuOfKappa (φ κ : ℝ) : ℝ :=
  min φ (1 / 2 - Real.sqrt (1 / 4 - κ / 4))

/-- Single-step maxmin unlinkability entropy $\mathcal{H}_{\mathrm{r}, i}(\kappa_i)$ in nats. -/
def stepMaxminEntropyOfKappa (φ κ : ℝ) : ℝ :=
  Real.binEntropy (stepNuOfKappa φ κ)

/-- Single-step maxmin unlinkability entropy $\mathcal{H}_{\mathrm{r}, i}(\kappa_i)$ in bits,
matching Algorithm 1 (`algo_obfsc`, line 613). -/
def stepMaxminEntropyBitsOfKappa (φ κ : ℝ) : ℝ :=
  binEntropyBits (stepNuOfKappa φ κ)

lemma stepNuOfKappa_def (φ κ : ℝ) :
    stepNuOfKappa φ κ = min φ (1 / 2 - Real.sqrt (1 / 4 - κ / 4)) := by
  unfold stepNuOfKappa; rfl

lemma stepMaxminEntropyOfKappa_def (φ κ : ℝ) :
    stepMaxminEntropyOfKappa φ κ = Real.binEntropy (stepNuOfKappa φ κ) := by
  unfold stepMaxminEntropyOfKappa; rfl

lemma stepMaxminEntropyBitsOfKappa_def (φ κ : ℝ) :
    stepMaxminEntropyBitsOfKappa φ κ = binEntropyBits (stepNuOfKappa φ κ) := by
  unfold stepMaxminEntropyBitsOfKappa; rfl

lemma stepNuOfKappa_nonneg {φ κ : ℝ} (hφ0 : 0 ≤ φ) (hκ0 : 0 ≤ κ) :
    0 ≤ stepNuOfKappa φ κ := by
  rw [stepNuOfKappa_def]
  refine le_min hφ0 ?_
  have hsq : Real.sqrt (1 / 4 - κ / 4) ≤ 1 / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  linarith

lemma stepNuOfKappa_le_phi (φ κ : ℝ) :
    stepNuOfKappa φ κ ≤ φ := by
  rw [stepNuOfKappa_def]
  exact min_le_left _ _

lemma stepNuOfKappa_le_half {φ : ℝ} (hφ : φ ≤ 1 / 2) (κ : ℝ) :
    stepNuOfKappa φ κ ≤ 1 / 2 :=
  (stepNuOfKappa_le_phi φ κ).trans hφ

/-- Equivalence between `stepNuOfKappa φ (4 * d / Δ ^ 2)` and
`min φ (optimalMinorPosterior Δ d)` for $0 < \Delta$ and $0 \le d \le \Delta^2 / 4$. -/
theorem stepNuOfKappa_eq_optimalMinorPosterior {Δ φ d : ℝ} (hΔ : 0 < Δ)
    (hd0 : 0 ≤ d) (hd : d ≤ Δ ^ 2 / 4) :
    stepNuOfKappa φ (4 * d / Δ ^ 2) = min φ (optimalMinorPosterior Δ d) := by
  rw [stepNuOfKappa_def, optimalMinorPosterior_of_pos hΔ hd0 hd]
  congr 1
  have hrad_nonneg : 0 ≤ Δ ^ 2 - 4 * d := by linarith
  have hrad_eq : 1 / 4 - 4 * d / Δ ^ 2 / 4 = (Δ ^ 2 - 4 * d) / (2 * Δ) ^ 2 := by
    field_simp [hΔ.ne']
    ring
  rw [hrad_eq, Real.sqrt_div hrad_nonneg, Real.sqrt_sq (by positivity)]
  field_simp [hΔ.ne']

/-- Marginal entropy gain $\frac{\partial \mathcal{H}_{\mathrm{r}, i}}{\partial \tilde{D}_i}$
in nats as a function of $\Delta_i$ and $\kappa_i = 4\tilde{D}_i / \Delta_i^2$, matching
Eq. `(eqn:opt_req)`:
$$\frac{1}{\Delta_i^2 \sqrt{1 - \kappa_i}}\log\left(\frac{1 + \sqrt{1 - \kappa_i}}
{1 - \sqrt{1 - \kappa_i}}\right).$$ -/
def marginalEntropyUtility (Δ κ : ℝ) : ℝ :=
  1 / (Δ ^ 2 * Real.sqrt (1 - κ)) *
    Real.log ((1 + Real.sqrt (1 - κ)) / (1 - Real.sqrt (1 - κ)))

/-- Left-hand marginal entropy slope at the saturation cap
$\tilde{D}_i = \Delta_i^2 \varphi(1 - \varphi)$ (equals `marginalEntropyUtility Δ (4 * φ * (1 - φ))`
for $\varphi < 1/2$, and its continuous limit $2 / \Delta^2$ at $\varphi = 1/2$). -/
def capMarginalSlope (Δ φ : ℝ) : ℝ :=
  if φ = 1 / 2 then 2 / Δ ^ 2 else marginalEntropyUtility Δ (4 * (φ * (1 - φ)))

lemma marginalEntropyUtility_def (Δ κ : ℝ) :
    marginalEntropyUtility Δ κ =
      1 / (Δ ^ 2 * Real.sqrt (1 - κ)) *
        Real.log ((1 + Real.sqrt (1 - κ)) / (1 - Real.sqrt (1 - κ))) := by
  unfold marginalEntropyUtility; rfl

lemma capMarginalSlope_def (Δ φ : ℝ) :
    capMarginalSlope Δ φ =
      if φ = 1 / 2 then 2 / Δ ^ 2 else marginalEntropyUtility Δ (4 * (φ * (1 - φ))) := by
  unfold capMarginalSlope; rfl

lemma marginalEntropyUtility_pos {Δ κ : ℝ} (hΔ : 0 < Δ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    0 < marginalEntropyUtility Δ κ := by
  rw [marginalEntropyUtility_def]
  set s := Real.sqrt (1 - κ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hratio : 1 < (1 + s) / (1 - s) := by
    rw [one_lt_div (by linarith)]
    linarith
  exact mul_pos (div_pos zero_lt_one (by positivity)) (Real.log_pos hratio)

lemma capMarginalSlope_pos {Δ φ : ℝ} (hΔ : 0 < Δ) (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) :
    0 < capMarginalSlope Δ φ := by
  unfold capMarginalSlope
  split_ifs with hhalf
  · positivity
  · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
    have hκ0 : 0 < 4 * (φ * (1 - φ)) := by nlinarith
    have hκ1 : 4 * (φ * (1 - φ)) < 1 := by nlinarith [sq_nonneg (1 - 2 * φ)]
    exact marginalEntropyUtility_pos hΔ hκ0 hκ1

private def marginalPsi (s : ℝ) : ℝ :=
  1 / s * Real.log ((1 + s) / (1 - s))

private lemma marginalPsi_continuousOn : ContinuousOn marginalPsi (Ioo (0 : ℝ) 1) := by
  intro s hs
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hs2 : 0 < 1 + s := by linarith
  refine ((continuousAt_const.div continuousAt_id hs0.ne').mul ?_).continuousWithinAt
  exact ((continuousAt_const.add continuousAt_id).div
    (continuousAt_const.sub continuousAt_id) hs1.ne').log (div_pos hs2 hs1).ne'

private lemma marginalPsi_strictMonoOn : StrictMonoOn marginalPsi (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) marginalPsi_continuousOn ?_
  intro s hs
  rw [interior_Ioo] at hs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h2s : 0 < 1 + s := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / s ^ 2) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id s) hs0.ne').congr_deriv ?_
    dsimp [id]
    ring
  have hd_ratio : HasDerivAt (fun t ↦ (1 + t) / (1 - t)) (2 / (1 - s) ^ 2) s := by
    have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    refine (((hasDerivAt_id s).const_add (1 : ℝ)).div hsub h1s.ne').congr_deriv ?_
    dsimp [id]
    ring
  have hd_log : HasDerivAt (fun t ↦ Real.log ((1 + t) / (1 - t)))
      (2 / ((1 + s) * (1 - s))) s := by
    refine (hd_ratio.log (div_pos h2s h1s).ne').congr_deriv ?_
    field_simp [h2s.ne', h1s.ne']
  have hd_ψ : HasDerivAt marginalPsi
      (1 / s * (1 / (1 + s) + 1 / (1 - s) -
        1 / s * Real.log ((1 + s) / (1 - s)))) s := by
    refine (hd1.mul hd_log).congr_deriv ?_
    field_simp [hs0.ne', h2s.ne', h1s.ne']
    ring
  rw [hd_ψ.deriv]
  have hlog : Real.log ((1 + s) / (1 - s)) < s * (1 / (1 + s) + 1 / (1 - s)) := by
    let g : ℝ → ℝ := fun u ↦ u * (1 / (1 + u) + 1 / (1 - u)) - Real.log ((1 + u) / (1 - u))
    have hg_mono : StrictMonoOn g (Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
      · intro u hu
        have hu1 : 0 < 1 + u := by linarith [hu.1]
        have hu2 : 0 < 1 - u := sub_pos.mpr hu.2
        refine ((continuousAt_id.mul ((continuousAt_const.div
          (continuousAt_const.add continuousAt_id) hu1.ne').add
          (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
          hu2.ne'))).sub ?_).continuousWithinAt
        exact ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) hu2.ne').log (div_pos hu1 hu2).ne'
      · intro u hu
        rw [interior_Ico] at hu
        have hu0 : 0 < u := hu.1
        have hu1 : 0 < 1 + u := by linarith
        have hu2 : 0 < 1 - u := sub_pos.mpr hu.2
        have hd_a : HasDerivAt (fun t ↦ 1 / (1 + t)) (-1 / (1 + u) ^ 2) u := by
          refine ((hasDerivAt_const u (1 : ℝ)).div
            ((hasDerivAt_id u).const_add (1 : ℝ)) hu1.ne').congr_deriv ?_
          dsimp [id]
          ring
        have hd_b : HasDerivAt (fun t ↦ 1 / (1 - t)) (1 / (1 - u) ^ 2) u := by
          have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
          refine ((hasDerivAt_const u (1 : ℝ)).div hsub hu2.ne').congr_deriv ?_
          ring
        have hd_r : HasDerivAt (fun t ↦ (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
          have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
          refine (((hasDerivAt_id u).const_add (1 : ℝ)).div hsub hu2.ne').congr_deriv ?_
          dsimp [id]
          ring
        have hd_l : HasDerivAt (fun t ↦ Real.log ((1 + t) / (1 - t)))
            (1 / (1 + u) + 1 / (1 - u)) u := by
          refine (hd_r.log (div_pos hu1 hu2).ne').congr_deriv ?_
          field_simp [hu1.ne', hu2.ne']
          ring
        have hd_g : HasDerivAt g (4 * u ^ 2 / ((1 + u) ^ 2 * (1 - u) ^ 2)) u := by
          refine (((hasDerivAt_id u).mul (hd_a.add hd_b)).sub hd_l).congr_deriv ?_
          dsimp [id]
          field_simp [hu1.ne', hu2.ne']
          ring
        rw [hd_g.deriv]
        positivity
    have hlt := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hs0.le, hs1⟩ hs0
    simp only [g, zero_mul, add_zero, sub_zero, div_one, Real.log_one, sub_self] at hlt
    linarith
  have hbr : 0 < 1 / (1 + s) + 1 / (1 - s) - 1 / s * Real.log ((1 + s) / (1 - s)) := by
    have : 1 / s * Real.log ((1 + s) / (1 - s)) < 1 / (1 + s) + 1 / (1 - s) := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hs0]
      linarith
    linarith
  exact mul_pos (div_pos zero_lt_one hs0) hbr

lemma marginalEntropyUtility_strictAntiOn {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAntiOn (marginalEntropyUtility Δ) (Ioo (0 : ℝ) 1) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have hs₁0 : 0 < Real.sqrt (1 - κ₁) := Real.sqrt_pos.mpr (by linarith [hκ₁.2])
  have hs₁1 : Real.sqrt (1 - κ₁) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith [hκ₁.1])
  have hs₂0 : 0 < Real.sqrt (1 - κ₂) := Real.sqrt_pos.mpr (by linarith [hκ₂.2])
  have hs₂1 : Real.sqrt (1 - κ₂) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith [hκ₂.1])
  have hs_lt : Real.sqrt (1 - κ₂) < Real.sqrt (1 - κ₁) :=
    Real.sqrt_lt_sqrt (by linarith [hκ₂.2]) (by linarith)
  have hψ := marginalPsi_strictMonoOn ⟨hs₂0, hs₂1⟩ ⟨hs₁0, hs₁1⟩ hs_lt
  simp only [marginalEntropyUtility_def, marginalPsi] at hψ ⊢
  have hdiv : ∀ s : ℝ, 1 / (Δ ^ 2 * s) * Real.log ((1 + s) / (1 - s)) =
      (1 / Δ ^ 2) * (1 / s * Real.log ((1 + s) / (1 - s))) := fun s ↦ by ring
  rw [hdiv, hdiv]
  exact mul_lt_mul_of_pos_left hψ (div_pos zero_lt_one (sq_pos_of_pos hΔ))

private lemma deriv_entropyDistortionCurve_eq_marginal {Δ d : ℝ} (hΔ : 0 < Δ) (hd0 : 0 < d)
    (hd_quarter : d < Δ ^ 2 / 4) :
    1 / (Δ * Real.sqrt (Δ ^ 2 - 4 * d)) *
      Real.log ((Δ + Real.sqrt (Δ ^ 2 - 4 * d)) / (Δ - Real.sqrt (Δ ^ 2 - 4 * d))) =
    marginalEntropyUtility Δ (4 * d / Δ ^ 2) := by
  rw [marginalEntropyUtility_def]
  have hθ_eq : Real.sqrt (Δ ^ 2 - 4 * d) = Δ * Real.sqrt (1 - 4 * d / Δ ^ 2) := by
    have h1 : Δ ^ 2 - 4 * d = Δ ^ 2 * (1 - 4 * d / Δ ^ 2) := by
      field_simp [hΔ.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ.le]
  rw [hθ_eq]
  congr 1
  · field_simp [hΔ.ne']
  · congr 1
    have hpos_s : 0 < Real.sqrt (1 - 4 * d / Δ ^ 2) := by
      rw [Real.sqrt_pos, sub_pos, div_lt_one (sq_pos_of_pos hΔ)]
      linarith
    have hlt1 : Real.sqrt (1 - 4 * d / Δ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      have : 0 < 4 * d / Δ ^ 2 := div_pos (by positivity) (sq_pos_of_pos hΔ)
      linarith
    have hsub_ne : 1 - Real.sqrt (1 - 4 * d / Δ ^ 2) ≠ 0 := by linarith
    field_simp [hΔ.ne', hsub_ne]

/-- **Stationarity derivative identity (`eqn:opt_req`)**: on the active interior
$0 < \tilde{D}_i < \Delta_i^2 \varphi(1 - \varphi)$, the derivative of step maxmin entropy
with respect to $\tilde{D}_i$ equals `marginalEntropyUtility Δ_i κ_i` with
$\kappa_i = 4\tilde{D}_i / \Delta_i^2$. -/
theorem hasDerivAt_stepMaxminEntropy_budget {Δ φ d : ℝ} (hΔ : 0 < Δ) (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hd0 : 0 < d) (hd_cap : d < Δ ^ 2 * (φ * (1 - φ))) :
    HasDerivAt (fun t ↦ stepMaxminEntropyOfKappa φ (4 * t / Δ ^ 2))
      (marginalEntropyUtility Δ (4 * d / Δ ^ 2)) d := by
  have h1φ : 0 < 1 - φ := by linarith [hφ0, hφ_half]
  have hφ_cap : Δ ^ 2 * (φ * (1 - φ)) ≤ Δ ^ 2 / 4 :=
    minCondDistortion_le_quarter (sq_nonneg Δ) φ
  have hd_quarter : d < Δ ^ 2 / 4 := hd_cap.trans_le hφ_cap
  have hp_lt_φ : optimalMinorPosterior Δ d < φ := by
    rw [optimalMinorPosterior_of_pos hΔ hd0.le hd_quarter.le]
    have hlo : Δ * (1 - 2 * φ) < Real.sqrt (Δ ^ 2 - 4 * d) := by
      rw [Real.lt_sqrt (mul_nonneg hΔ.le (by linarith [h1φ]))]
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hcont_p : ContinuousAt (optimalMinorPosterior Δ) d := by
    have heq : optimalMinorPosterior Δ = fun x ↦
        (Δ - Real.sqrt (Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4)))) / (2 * Δ) := by
      ext x
      rcases le_total x 0 with hx0 | hx0
      · have hm : max 0 (min x (Δ ^ 2 / 4)) = 0 := by
          rw [min_eq_left (hx0.trans (by positivity)), max_eq_left hx0]
        rw [hm, mul_zero, sub_zero, Real.sqrt_sq hΔ.le, sub_self, zero_div]
        have h0 : optimalMinorPosterior Δ 0 = 0 := by
          rw [optimalMinorPosterior_of_pos hΔ le_rfl (by positivity), mul_zero, sub_zero,
            Real.sqrt_sq hΔ.le, sub_self, zero_div]
        exact le_antisymm ((optimalMinorPosterior_mono hΔ hx0).trans_eq h0)
          (optimalMinorPosterior_nonneg Δ x)
      · rcases le_total x (Δ ^ 2 / 4) with hxq | hxq
        · have hm : max 0 (min x (Δ ^ 2 / 4)) = x := by
            rw [min_eq_left hxq, max_eq_right hx0]
          rw [hm, optimalMinorPosterior_of_pos hΔ hx0 hxq]
        · have hq0 : 0 ≤ Δ ^ 2 / 4 := by positivity
          have hm : max 0 (min x (Δ ^ 2 / 4)) = Δ ^ 2 / 4 := by
            rw [min_eq_right hxq, max_eq_right hq0]
          rw [hm, optimalMinorPosterior_of_ge_quarter hΔ hxq]
          have hz : Δ ^ 2 - 4 * (Δ ^ 2 / 4) = 0 := by ring
          rw [hz, Real.sqrt_zero, sub_zero]
          field_simp [hΔ.ne']
    rw [heq]
    have hcont_inner : Continuous fun x : ℝ ↦
        Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4)) :=
      continuous_const.sub (continuous_const.mul
        (continuous_const.max (continuous_id.min continuous_const)))
    exact ((continuous_const.sub (Real.continuous_sqrt.comp hcont_inner)).div_const
      (2 * Δ)).continuousAt
  have hev_p : ∀ᶠ t in nhds d,
      optimalMinorPosterior Δ t < φ ∧ t ∈ Ioo (0 : ℝ) (Δ ^ 2 / 4) :=
    (hcont_p.eventually (gt_mem_nhds hp_lt_φ)).and (Ioo_mem_nhds hd0 hd_quarter)
  have hev : (fun t ↦ stepMaxminEntropyOfKappa φ (4 * t / Δ ^ 2)) =ᶠ[nhds d]
      entropyDistortionCurve Δ := by
    filter_upwards [hev_p] with t ht
    rw [stepMaxminEntropyOfKappa_def,
      stepNuOfKappa_eq_optimalMinorPosterior hΔ ht.2.1.le ht.2.2.le,
      min_eq_right ht.1.le, entropyDistortionCurve_def]
  have hd_curve := hasDerivAt_entropyDistortionCurve hΔ hd0 hd_quarter
  rw [deriv_entropyDistortionCurve_eq_marginal hΔ hd0 hd_quarter] at hd_curve
  exact hd_curve.congr_of_eventuallyEq hev

private lemma concaveOn_tangent_bound {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hderiv : HasDerivAt f f' x) :
    f y ≤ f x + f' * (y - x) := by
  by_cases hxy : y = x
  · subst hxy; simp
  · have hsl : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • (y - x)) - f x))
        (nhdsWithin 0 (Ioi 0)) (nhds (f' * (y - x))) := by
      have hx0 : x + (0 : ℝ) * (y - x) = x := by ring
      have hderiv0 : HasDerivAt f f' (x + (0 : ℝ) * (y - x)) := by rwa [hx0]
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s * (y - x))) (f' * (y - x)) 0 := by
        refine (hderiv0.comp (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x)).congr_deriv ?_
        simp [mul_comm]
      have h1 := hcomp.tendsto_slope_zero
      have h2 := h1.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
      refine Filter.Tendsto.congr' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with s _
      simp only [smul_eq_mul, hx0, zero_add]
    have hge : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0),
        f y - f x ≤ s⁻¹ • (f (x + s • (y - x)) - f x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hs0 : 0 < s := hs.1
      have hs1 : s < 1 := hs.2
      have hcomb : (1 - s) * x + s * y = x + s • (y - x) := by
        simp only [smul_eq_mul]; ring
      have hc := hf.2 hx hy (sub_nonneg.mpr hs1.le) hs0.le (sub_add_cancel 1 s)
      simp only [smul_eq_mul, hcomb] at hc
      simp only [smul_eq_mul]
      rw [inv_mul_eq_div, le_div_iff₀ hs0]
      linarith
    have hlim_le := ge_of_tendsto hsl hge
    linarith

private lemma binEntropy_le_log_two_sub_two_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.binEntropy t + 2 * (t - 1 / 2) ^ 2
  have hd1 : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (Real.log (1 - u) - Real.log u + 4 * (u - 1 / 2)) u := by
    intro u hu
    have h1 := Real.hasDerivAt_binEntropy hu.1.ne' hu.2.ne
    have h2 : HasDerivAt (fun x ↦ 2 * (x - 1 / 2) ^ 2) (4 * (u - 1 / 2)) u := by
      refine ((((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 2).const_mul (2 : ℝ)).congr_deriv ?_
      dsimp [id]
      ring
    exact h1.add h2
  have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact (Real.binEntropy_continuous.add
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd1 t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hev : deriv g =ᶠ[nhds t] fun u ↦ Real.log (1 - u) - Real.log u + 4 * (u - 1 / 2) := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
        exact (hd1 u hu).deriv
      have hd2 : HasDerivAt (fun u ↦ Real.log (1 - u) - Real.log u + 4 * (u - 1 / 2))
          (-1 / (t * (1 - t)) + 4) t := by
        have hlog1 : HasDerivAt (fun u ↦ Real.log (1 - u)) (-1 / (1 - t)) t := by
          have hsub : HasDerivAt (fun u ↦ 1 - u) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          refine (hsub.log (sub_pos.mpr ht1).ne').congr_deriv ?_
          ring
        have hlog2 : HasDerivAt Real.log (1 / t) t := by
          simpa using Real.hasDerivAt_log ht0.ne'
        have hlin : HasDerivAt (fun u ↦ 4 * (u - 1 / 2)) 4 t := by
          simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (4 : ℝ)
        refine ((hlog1.sub hlog2).add hlin).congr_deriv ?_
        field_simp [ht0.ne', (sub_pos.mpr ht1).ne']
        ring
      exact (hd2.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hev : deriv g =ᶠ[nhds t] fun u ↦ Real.log (1 - u) - Real.log u + 4 * (u - 1 / 2) := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
        exact (hd1 u hu).deriv
      have hd2 : HasDerivAt (fun u ↦ Real.log (1 - u) - Real.log u + 4 * (u - 1 / 2))
          (-1 / (t * (1 - t)) + 4) t := by
        have hlog1 : HasDerivAt (fun u ↦ Real.log (1 - u)) (-1 / (1 - t)) t := by
          have hsub : HasDerivAt (fun u ↦ 1 - u) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          refine (hsub.log (sub_pos.mpr ht1).ne').congr_deriv ?_
          ring
        have hlog2 : HasDerivAt Real.log (1 / t) t := by
          simpa using Real.hasDerivAt_log ht0.ne'
        have hlin : HasDerivAt (fun u ↦ 4 * (u - 1 / 2)) 4 t := by
          simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (4 : ℝ)
        refine ((hlog1.sub hlog2).add hlin).congr_deriv ?_
        field_simp [ht0.ne', (sub_pos.mpr ht1).ne']
        ring
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hev.deriv_eq, hd2.deriv, neg_div]
      have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
      have hinv_ge : 4 ≤ 1 / (t * (1 - t)) := by
        rw [le_div_iff₀ hprod_pos]
        linarith
      linarith
  have hsymm : g (1 - p) = g p := by
    dsimp [g]
    rw [Real.binEntropy_one_sub]
    ring
  have hhalf_comb : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  have hc := hg_conc.2 ⟨hp0, hp1⟩ ⟨sub_nonneg.mpr hp1, by linarith⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hhalf_comb, hsymm] at hc
  have g_half : g (1 / 2) = Real.log 2 := by
    simp [g, Real.binEntropy_two_inv]
  linarith [show g p = Real.binEntropy p + 2 * (p - 1 / 2) ^ 2 from rfl]

private lemma entropyDistortionCurve_le_cap_tangent {Δ φ t : ℝ} (hΔ : 0 < Δ) (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (ht0 : 0 ≤ t) (ht_cap : t ≤ Δ ^ 2 * (φ * (1 - φ))) :
    entropyDistortionCurve Δ t ≤
      Real.binEntropy φ + capMarginalSlope Δ φ * (t - Δ ^ 2 * (φ * (1 - φ))) := by
  set cap := Δ ^ 2 * (φ * (1 - φ))
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hcap_le_q : cap ≤ Δ ^ 2 / 4 := minCondDistortion_le_quarter (sq_nonneg Δ) φ
  by_cases hhalf : φ = 1 / 2
  · subst hhalf
    have hcap_eq : cap = Δ ^ 2 / 4 := by dsimp [cap]; ring
    have hslope : capMarginalSlope Δ (1 / 2) = 2 / Δ ^ 2 := by simp [capMarginalSlope]
    rw [hcap_eq, hslope, one_div, Real.binEntropy_two_inv]
    have hht : t ≤ Δ ^ 2 / 4 := by linarith [hcap_eq]
    have hp_mem : optimalMinorPosterior Δ t ∈ Icc (0 : ℝ) 1 :=
      ⟨optimalMinorPosterior_nonneg Δ t, (optimalMinorPosterior_le_half Δ t).trans (by norm_num)⟩
    have hquad := binEntropy_le_log_two_sub_two_sq hp_mem.1 hp_mem.2
    have hsq_id : (optimalMinorPosterior Δ t - 1 / 2) ^ 2 = (Δ ^ 2 / 4 - t) / Δ ^ 2 := by
      rw [optimalMinorPosterior_of_pos hΔ ht0 hht]
      have hrad : 0 ≤ Δ ^ 2 - 4 * t := by linarith
      have hsub : (Δ - Real.sqrt (Δ ^ 2 - 4 * t)) / (2 * Δ) - 1 / 2 =
          -Real.sqrt (Δ ^ 2 - 4 * t) / (2 * Δ) := by
        field_simp [hΔ.ne']; ring
      rw [hsub, div_pow, neg_sq, Real.sq_sqrt hrad]
      field_simp [hΔ.ne']
      ring
    rw [entropyDistortionCurve_def]
    have htwo : 2 * (optimalMinorPosterior Δ t - 1 / 2) ^ 2 = (2 / Δ ^ 2) * (Δ ^ 2 / 4 - t) := by
      rw [hsq_id]; ring
    linarith
  · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
    have h1φ_pos : 0 < 1 - φ := by linarith
    have hcap0 : 0 < cap := by dsimp [cap]; positivity
    have hcap_lt_q : cap < Δ ^ 2 / 4 := by
      dsimp [cap]; nlinarith [sq_pos_of_pos hΔ, sq_pos_of_pos (sub_pos.mpr hφ_lt)]
    have hslope : capMarginalSlope Δ φ = marginalEntropyUtility Δ (4 * cap / Δ ^ 2) := by
      have hκ_eq : 4 * cap / Δ ^ 2 = 4 * (φ * (1 - φ)) := by
        dsimp [cap]; field_simp [hΔ.ne']
      rw [capMarginalSlope, ite_eq_right_iff.mpr fun h ↦ absurd h hhalf, hκ_eq]
    have hf_cap : entropyDistortionCurve Δ cap = Real.binEntropy φ := by
      rw [entropyDistortionCurve_def, optimalMinorPosterior_sqError hΔ hφ0.le hφ1,
        min_eq_left (by linarith [hφ_half])]
    have hd_cap := hasDerivAt_entropyDistortionCurve hΔ hcap0 hcap_lt_q
    rw [deriv_entropyDistortionCurve_eq_marginal hΔ hcap0 hcap_lt_q] at hd_cap
    have htan := concaveOn_tangent_bound (concaveOn_entropyDistortionCurve_Ici hΔ.le)
      hcap0.le ht0 hd_cap
    rw [hf_cap, ← hslope] at htan
    exact htan

/-- **Global KKT optimality for multi-step distortion allocation (`eqn:opt_req`)**:
Any feasible step distortion allocation $(d^*_k)_{k \in \mathrm{Fin}\, m}$ satisfying the KKT
stationarity conditions with Lagrange multiplier $C \ge 0$ globally maximizes
$\sum_{k : \mathrm{Fin}\, m} \mathrm{binEntropy}(\min\{\varphi, p_{\Delta_k}(d_k)\})$ over all
feasible nonnegative allocations satisfying $\sum_k d_k \le \tilde{D}$. -/
theorem kkt_global_optimal_allocation {m : ℕ} (Δ : Fin m → ℝ) (hΔ : ∀ k, 0 ≤ Δ k)
    {φ D_tilde C : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hC0 : 0 ≤ C)
    (d_opt : Fin m → ℝ)
    (hopt_nonneg : ∀ k, 0 ≤ d_opt k)
    (hopt_cap : ∀ k, d_opt k ≤ (Δ k) ^ 2 * (φ * (1 - φ)))
    (hopt_sum : ∑ k : Fin m, d_opt k ≤ D_tilde)
    (hKKT_zero : C = 0 → ∀ k, d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)))
    (hKKT_pos : 0 < C →
      (∑ k : Fin m, d_opt k = D_tilde) ∧
      ∀ k, 0 < Δ k →
        0 < d_opt k ∧
        (d_opt k < (Δ k) ^ 2 * (φ * (1 - φ)) →
          marginalEntropyUtility (Δ k) (4 * d_opt k / (Δ k) ^ 2) = C) ∧
        (d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)) →
          C ≤ capMarginalSlope (Δ k) φ))
    (d : Fin m → ℝ) (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : ∑ k : Fin m, d k ≤ D_tilde) :
    ∑ k : Fin m, Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k))) ≤
      ∑ k : Fin m, Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) := by
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hstep_bound : ∀ k : Fin m,
      Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k))) ≤
        Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) + C * (d k - d_opt k) := by
    intro k
    have hnu_le : min φ (optimalMinorPosterior (Δ k) (d k)) ≤ φ := min_le_left _ _
    have hnu_nonneg : 0 ≤ min φ (optimalMinorPosterior (Δ k) (d k)) :=
      le_min hφ0.le (optimalMinorPosterior_nonneg (Δ k) (d k))
    have hent_le_φ : Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k))) ≤
        Real.binEntropy φ :=
      Real.binEntropy_strictMonoOn.monotoneOn
        ⟨hnu_nonneg, by simpa only [one_div] using hnu_le.trans hφ_half⟩
        ⟨hφ0.le, by simpa only [one_div] using hφ_half⟩ hnu_le
    have hent_le_curve : Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k))) ≤
        entropyDistortionCurve (Δ k) (d k) := by
      rw [entropyDistortionCurve_def]
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨hnu_nonneg, by simpa only [one_div] using hnu_le.trans hφ_half⟩
        ⟨optimalMinorPosterior_nonneg (Δ k) (d k),
          by simpa only [one_div] using optimalMinorPosterior_le_half (Δ k) (d k)⟩
        (min_le_right _ _)
    rcases eq_or_lt_of_le (hΔ k) with hΔ0 | hΔpos
    · have h0 : Δ k = 0 := hΔ0.symm
      have hopt0 : d_opt k = 0 := le_antisymm (by simpa [h0] using hopt_cap k) (hopt_nonneg k)
      have hopt_p : optimalMinorPosterior (Δ k) (d_opt k) = 1 / 2 :=
        optimalMinorPosterior_of_nonpos h0.le
      have hopt_min : min φ (optimalMinorPosterior (Δ k) (d_opt k)) = φ := by
        rw [hopt_p, min_eq_left hφ_half]
      rw [hopt_min, hopt0, sub_zero]
      nlinarith [hd_nonneg k]
    · by_cases hsat : d_opt k = (Δ k) ^ 2 * (φ * (1 - φ))
      · have hopt_ent :
            Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) =
              Real.binEntropy φ := by
          have hmin : min φ (min φ (1 - φ)) = φ :=
            min_eq_left (le_min le_rfl (by linarith [hφ_half]))
          rw [hsat, optimalMinorPosterior_sqError hΔpos hφ0.le hφ1, hmin]
        rw [hopt_ent]
        rcases eq_or_lt_of_le hC0 with rfl | hCpos
        · simp [hent_le_φ]
        · obtain ⟨_, hpos_k⟩ := hKKT_pos hCpos
          have hC_le_slope : C ≤ capMarginalSlope (Δ k) φ := (hpos_k k hΔpos).2.2 hsat
          by_cases hdk : d_opt k ≤ d k
          · nlinarith [hent_le_φ]
          · push Not at hdk
            have hdk_cap : d k ≤ (Δ k) ^ 2 * (φ * (1 - φ)) := hdk.le.trans (hopt_cap k)
            have h2 := entropyDistortionCurve_le_cap_tangent hΔpos hφ0 hφ_half (hd_nonneg k) hdk_cap
            rw [← hsat] at h2
            have h3 : capMarginalSlope (Δ k) φ * (d k - d_opt k) ≤ C * (d k - d_opt k) := by
              nlinarith
            linarith
      · have hopt_lt_cap : d_opt k < (Δ k) ^ 2 * (φ * (1 - φ)) :=
          lt_of_le_of_ne (hopt_cap k) hsat
        have hCpos : 0 < C := by
          rcases eq_or_lt_of_le hC0 with hCzero | hpos
          · exact absurd (hKKT_zero hCzero.symm k) hsat
          · exact hpos
        obtain ⟨_, hpos_k⟩ := hKKT_pos hCpos
        obtain ⟨hopt_pos, hstat_eq, _⟩ := hpos_k k hΔpos
        have hopt_lt_q : d_opt k < (Δ k) ^ 2 / 4 :=
          hopt_lt_cap.trans_le (minCondDistortion_le_quarter (sq_nonneg _) φ)
        have hopt_ent : Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) =
            entropyDistortionCurve (Δ k) (d_opt k) := by
          have hp_le : optimalMinorPosterior (Δ k) (d_opt k) ≤ φ := by
            have := optimalMinorPosterior_mono hΔpos (hopt_cap k)
            rwa [optimalMinorPosterior_sqError hΔpos hφ0.le hφ1,
              min_eq_left (by linarith [hφ_half])] at this
          rw [min_eq_right hp_le, entropyDistortionCurve_def]
        have hd_curve := hasDerivAt_entropyDistortionCurve hΔpos hopt_pos hopt_lt_q
        rw [deriv_entropyDistortionCurve_eq_marginal hΔpos hopt_pos hopt_lt_q,
          hstat_eq hopt_lt_cap] at hd_curve
        have htan := concaveOn_tangent_bound (concaveOn_entropyDistortionCurve_Ici hΔpos.le)
          hopt_pos.le (hd_nonneg k) hd_curve
        rw [← hopt_ent] at htan
        exact hent_le_curve.trans htan
  calc ∑ k : Fin m, Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k)))
      ≤ ∑ k : Fin m,
          (Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) +
            C * (d k - d_opt k)) :=
        Finset.sum_le_sum fun k _ ↦ hstep_bound k
    _ = (∑ k : Fin m, Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k)))) +
          C * ((∑ k : Fin m, d k) - (∑ k : Fin m, d_opt k)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin m, Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) := by
        have hopt_feas : (∑ k : Fin m, d_opt k) - D_tilde ≤ 0 := sub_nonpos.mpr hopt_sum
        rcases eq_or_lt_of_le hC0 with rfl | hCpos
        · nlinarith [hopt_feas]
        · obtain ⟨hsum_eq, _⟩ := hKKT_pos hCpos
          nlinarith

/-- **Normalized-budget ($\kappa_i = 4\tilde{D}_i / \Delta_i^2$) form of KKT global optimality
(`eqn:opt_req`)**: when all step separations satisfy $\Delta_k > 0$ and candidate allocations lie
within the physical range $d_k \in [0, \Delta_k^2 / 4]$, the KKT allocation globally maximizes
$\sum_k \mathcal{H}_{\mathrm{r}, k}(4 d_k / \Delta_k^2)$ without totalizing any division or
square root. -/
theorem kkt_global_optimal_allocation_kappa {m : ℕ} (Δ : Fin m → ℝ) (hΔ : ∀ k, 0 < Δ k)
    {φ D_tilde C : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hC0 : 0 ≤ C)
    (d_opt : Fin m → ℝ)
    (hopt_nonneg : ∀ k, 0 ≤ d_opt k)
    (hopt_cap : ∀ k, d_opt k ≤ (Δ k) ^ 2 * (φ * (1 - φ)))
    (hopt_sum : ∑ k : Fin m, d_opt k ≤ D_tilde)
    (hKKT_zero : C = 0 → ∀ k, d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)))
    (hKKT_pos : 0 < C →
      (∑ k : Fin m, d_opt k = D_tilde) ∧
      ∀ k, 0 < Δ k →
        0 < d_opt k ∧
        (d_opt k < (Δ k) ^ 2 * (φ * (1 - φ)) →
          marginalEntropyUtility (Δ k) (4 * d_opt k / (Δ k) ^ 2) = C) ∧
        (d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)) →
          C ≤ capMarginalSlope (Δ k) φ))
    (d : Fin m → ℝ) (hd_nonneg : ∀ k, 0 ≤ d k) (hd_quarter : ∀ k, d k ≤ (Δ k) ^ 2 / 4)
    (hd_sum : ∑ k : Fin m, d k ≤ D_tilde) :
    ∑ k : Fin m, stepMaxminEntropyOfKappa φ (4 * d k / (Δ k) ^ 2) ≤
      ∑ k : Fin m, stepMaxminEntropyOfKappa φ (4 * d_opt k / (Δ k) ^ 2) := by
  have hlhs : ∀ k : Fin m,
      stepMaxminEntropyOfKappa φ (4 * d k / (Δ k) ^ 2) =
        Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d k))) := fun k ↦ by
    rw [stepMaxminEntropyOfKappa_def,
      stepNuOfKappa_eq_optimalMinorPosterior (hΔ k) (hd_nonneg k) (hd_quarter k)]
  have hrhs : ∀ k : Fin m,
      stepMaxminEntropyOfKappa φ (4 * d_opt k / (Δ k) ^ 2) =
        Real.binEntropy (min φ (optimalMinorPosterior (Δ k) (d_opt k))) := fun k ↦ by
    rw [stepMaxminEntropyOfKappa_def,
      stepNuOfKappa_eq_optimalMinorPosterior (hΔ k) (hopt_nonneg k)
        ((hopt_cap k).trans (minCondDistortion_le_quarter (sq_nonneg _) φ))]
  simp_rw [hlhs, hrhs]
  exact kkt_global_optimal_allocation Δ (fun k ↦ (hΔ k).le) hφ0 hφ_half hC0 d_opt
    hopt_nonneg hopt_cap hopt_sum hKKT_zero hKKT_pos d hd_nonneg hd_sum

private lemma two_lt_marginalPsi {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    2 < marginalPsi s := by
  let g : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / (1 - u)) - 2 * u
  have hg_mono : StrictMonoOn g (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · intro u hu
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hu2 : 0 < 1 - u := sub_pos.mpr hu.2
      exact (((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hu2.ne').log
        (div_pos hu1 hu2).ne').sub (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 + u := by linarith
      have hu2 : 0 < 1 - u := sub_pos.mpr hu.2
      have hd_r : HasDerivAt (fun t ↦ (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
        have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        refine (((hasDerivAt_id u).const_add (1 : ℝ)).div hsub hu2.ne').congr_deriv ?_
        dsimp [id]
        ring
      have hd_g : HasDerivAt g (2 * u ^ 2 / ((1 + u) * (1 - u))) u := by
        refine ((hd_r.log (div_pos hu1 hu2).ne').sub
          ((hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv ?_
        field_simp [hu1.ne', hu2.ne']
        ring
      rw [hd_g.deriv]
      positivity
  have hlt := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hs0.le, hs1⟩ hs0
  simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at hlt
  rw [marginalPsi, one_div_mul_eq_div, lt_div_iff₀ hs0]
  linarith

private lemma marginalPsi_le_two_div {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    marginalPsi s ≤ 2 / (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hpos : 0 < (1 + s) / (1 - s) := div_pos (by linarith) h1s
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hsub : (1 + s) / (1 - s) - 1 = 2 * s / (1 - s) := by
    field_simp [h1s.ne']
    ring
  rw [marginalPsi]
  calc 1 / s * Real.log ((1 + s) / (1 - s))
      ≤ 1 / s * (2 * s / (1 - s)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hs0.le)
    _ = 2 / (1 - s) := by
        field_simp [hs0.ne', h1s.ne']

private lemma marginalEntropyUtility_eq_marginalPsi {Δ s : ℝ} (hΔ : 0 < Δ)
    (hs0 : 0 < s) :
    marginalEntropyUtility Δ (1 - s ^ 2) = marginalPsi s / Δ ^ 2 := by
  rw [marginalEntropyUtility_def, marginalPsi]
  have hrad : 1 - (1 - s ^ 2) = s ^ 2 := by ring
  rw [hrad, Real.sqrt_sq hs0.le]
  field_simp [hΔ.ne', hs0.ne']

private lemma capMarginalSlope_eq_marginalPsi {Δ φ : ℝ} (hΔ : 0 < Δ)
    (hφ_lt : φ < 1 / 2) :
    capMarginalSlope Δ φ = marginalPsi (1 - 2 * φ) / Δ ^ 2 := by
  rw [capMarginalSlope, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hφ_lt)]
  have h4 : 4 * (φ * (1 - φ)) = 1 - (1 - 2 * φ) ^ 2 := by ring
  rw [h4, marginalEntropyUtility_eq_marginalPsi hΔ (by linarith)]

private lemma exists_marginalPsi_eq {y : ℝ} (hy : 2 < y) :
    ∃ s ∈ Ioo (0 : ℝ) 1, marginalPsi s = y := by
  have hy0 : 0 < y := by linarith
  let s_hi : ℝ := min (1 / 2) ((y - 2) / y)
  let s₀ : ℝ := s_hi / 2
  let s₁ : ℝ := 1 - 1 / (Real.exp y + 2)
  have hfrac0 : 0 < (y - 2) / y := div_pos (by linarith) hy0
  have hs_hi0 : 0 < s_hi := lt_min (by norm_num) hfrac0
  have hs_hi1 : s_hi < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hs₀0 : 0 < s₀ := by dsimp [s₀]; linarith
  have hs₀_hi : s₀ < s_hi := by dsimp [s₀]; linarith
  have hs₀1 : s₀ < 1 := hs₀_hi.trans hs_hi1
  have h1s_hi : 2 / y ≤ 1 - s_hi := by
    have hle : s_hi ≤ (y - 2) / y := min_le_right _ _
    have h1 : 1 - (y - 2) / y = 2 / y := by field_simp [hy0.ne']; ring
    linarith
  have hdiv_le : 2 / (1 - s_hi) ≤ y := by
    rw [div_le_iff₀ (sub_pos.mpr hs_hi1)]
    have hmul := mul_le_mul_of_nonneg_left h1s_hi hy0.le
    rw [mul_div_cancel₀ _ hy0.ne'] at hmul
    linarith
  have hlt0 : marginalPsi s₀ < y :=
    (marginalPsi_strictMonoOn ⟨hs₀0, hs₀1⟩ ⟨hs_hi0, hs_hi1⟩ hs₀_hi).trans_le
      ((marginalPsi_le_two_div hs_hi0 hs_hi1).trans hdiv_le)
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hinv0 : 0 < 1 / (Real.exp y + 2) := div_pos zero_lt_one (by linarith)
  have hinv1 : 1 / (Real.exp y + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs₁0 : 0 < s₁ := by dsimp [s₁]; linarith
  have hs₁1 : s₁ < 1 := by dsimp [s₁]; linarith
  have hratio_gt : Real.exp y < (1 + s₁) / (1 - s₁) := by
    have h1s₁ : 1 - s₁ = 1 / (Real.exp y + 2) := by dsimp [s₁]; ring
    have hden_ne : Real.exp y + 2 ≠ 0 := by linarith
    have hrew : (1 + s₁) / (1 - s₁) = (1 + s₁) * (Real.exp y + 2) := by
      rw [h1s₁]; field_simp [hden_ne]
    rw [hrew]
    nlinarith
  have hlog_gt : y < Real.log ((1 + s₁) / (1 - s₁)) := by
    simpa [Real.log_exp] using Real.log_lt_log hexp_pos hratio_gt
  have hlt1 : y < marginalPsi s₁ := by
    rw [marginalPsi]
    have h1_lt_inv : 1 < 1 / s₁ := (one_lt_div hs₁0).mpr hs₁1
    nlinarith
  have hs₀_lt_s₁ : s₀ < s₁ := by
    by_contra hle
    push Not at hle
    have hmono := marginalPsi_strictMonoOn.monotoneOn ⟨hs₁0, hs₁1⟩ ⟨hs₀0, hs₀1⟩ hle
    linarith
  have hsub : Icc s₀ s₁ ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hs₀0.trans_le hx.1, hx.2.trans_lt hs₁1⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Ioo hs₀_lt_s₁.le
    (marginalPsi_continuousOn.mono hsub) ⟨hlt0, hlt1⟩
  exact ⟨s, hsub (Ioo_subset_Icc_self hs_mem), hs_eq⟩

private def marginalPsiInv (y : ℝ) : ℝ :=
  if hy : 2 < y then Classical.choose (exists_marginalPsi_eq hy) else 0

private lemma marginalPsiInv_mem {y : ℝ} (hy : 2 < y) :
    marginalPsiInv y ∈ Ioo (0 : ℝ) 1 := by
  simp only [marginalPsiInv, hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_marginalPsi_eq hy)).1

private lemma marginalPsi_marginalPsiInv {y : ℝ} (hy : 2 < y) :
    marginalPsi (marginalPsiInv y) = y := by
  simp only [marginalPsiInv, hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_marginalPsi_eq hy)).2

private lemma marginalPsiInv_lt_iff {y s : ℝ} (hy : 2 < y) (hs0 : 0 < s) (hs1 : s < 1) :
    marginalPsiInv y < s ↔ y < marginalPsi s := by
  conv_rhs => rw [← marginalPsi_marginalPsiInv hy]
  exact (marginalPsi_strictMonoOn.lt_iff_lt (marginalPsiInv_mem hy) ⟨hs0, hs1⟩).symm

private lemma lt_marginalPsiInv_iff {s y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hy : 2 < y) :
    s < marginalPsiInv y ↔ marginalPsi s < y := by
  conv_rhs => rw [← marginalPsi_marginalPsiInv hy]
  exact (marginalPsi_strictMonoOn.lt_iff_lt ⟨hs0, hs1⟩ (marginalPsiInv_mem hy)).symm

private lemma marginalPsiInv_continuousOn : ContinuousOn marginalPsiInv (Ioi (2 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  have hy₀_gt : 2 < y₀ := mem_Ioi.mp hy₀
  set s₀ := marginalPsiInv y₀
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := marginalPsiInv_mem hy₀_gt
  set δs := min (ε / 2) (min (s₀ / 2) ((1 - s₀) / 2))
  have hδs0 : 0 < δs := lt_min (by linarith) (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
  set s_lo := s₀ - δs
  set s_hi := s₀ + δs
  have hs_lo0 : 0 < s_lo := by
    have : δs ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [s_lo]; linarith [hs₀.1]
  have hs_hi1 : s_hi < 1 := by
    have : δs ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [s_hi]; linarith [hs₀.2]
  have hψ_lo : marginalPsi s_lo < y₀ := by
    rw [← marginalPsi_marginalPsiInv hy₀_gt]
    exact marginalPsi_strictMonoOn ⟨hs_lo0, by linarith⟩ hs₀ (by dsimp [s_lo]; linarith)
  have hψ_hi : y₀ < marginalPsi s_hi := by
    rw [← marginalPsi_marginalPsiInv hy₀_gt]
    exact marginalPsi_strictMonoOn hs₀ ⟨by linarith, hs_hi1⟩ (by dsimp [s_hi]; linarith)
  set δ := min (y₀ - marginalPsi s_lo) (marginalPsi s_hi - y₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun y hy hdist ↦ ?_⟩
  have hy_gt : 2 < y := mem_Ioi.mp hy
  rw [Real.dist_eq, abs_lt] at hdist
  have hδ_lo : δ ≤ y₀ - marginalPsi s_lo := min_le_left _ _
  have hδ_hi : δ ≤ marginalPsi s_hi - y₀ := min_le_right _ _
  have hs_gt : s_lo < marginalPsiInv y :=
    (lt_marginalPsiInv_iff hs_lo0 (by linarith) hy_gt).mpr (by linarith)
  have hs_lt : marginalPsiInv y < s_hi :=
    (marginalPsiInv_lt_iff hy_gt (by linarith) hs_hi1).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]
  have hδs_eps : δs ≤ ε / 2 := min_le_left _ _
  constructor <;> dsimp [s_lo, s_hi] at hs_gt hs_lt <;> linarith

private lemma marginalPsiInv_tendsto_two :
    Filter.Tendsto marginalPsiInv (nhdsWithin 2 (Ioi 2)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set s₁ := min (1 / 2 : ℝ) (ε / 2)
  have hs₁0 : 0 < s₁ := lt_min (by norm_num) (by linarith)
  have hs₁1 : s₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hψ_gt : 2 < marginalPsi s₁ := two_lt_marginalPsi hs₁0 hs₁1
  refine ⟨marginalPsi s₁ - 2, sub_pos.mpr hψ_gt, fun y hy hdist ↦ ?_⟩
  have hy_gt : 2 < y := mem_Ioi.mp hy
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hs_pos : 0 < marginalPsiInv y := (marginalPsiInv_mem hy_gt).1
  have hs_lt : marginalPsiInv y < s₁ :=
    (marginalPsiInv_lt_iff hy_gt hs₁0 hs₁1).mpr (by linarith)
  have hs₁_eps : s₁ ≤ ε / 2 := min_le_right _ _
  constructor <;> linarith

private def optCoordDist (Δ φ C : ℝ) : ℝ :=
  if 0 < Δ ∧ capMarginalSlope Δ φ < C then
    Δ ^ 2 * (1 - (marginalPsiInv (Δ ^ 2 * C)) ^ 2) / 4
  else
    Δ ^ 2 * (φ * (1 - φ))

private lemma optCoordDist_of_not_active {Δ φ C : ℝ}
    (h : ¬(0 < Δ ∧ capMarginalSlope Δ φ < C)) :
    optCoordDist Δ φ C = Δ ^ 2 * (φ * (1 - φ)) := by
  simp [optCoordDist, h]

private lemma optCoordDist_active_spec {Δ φ C : ℝ} (hΔ : 0 < Δ) (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hC : capMarginalSlope Δ φ < C) :
    0 < optCoordDist Δ φ C ∧
    optCoordDist Δ φ C < Δ ^ 2 * (φ * (1 - φ)) ∧
    marginalEntropyUtility Δ (4 * optCoordDist Δ φ C / Δ ^ 2) = C := by
  have h1φ : 0 < 1 - φ := by linarith
  have hy_gt : 2 < Δ ^ 2 * C := by
    by_cases hhalf : φ = 1 / 2
    · subst hhalf
      have hslope : capMarginalSlope Δ (1 / 2) = 2 / Δ ^ 2 := by simp [capMarginalSlope]
      rw [hslope] at hC
      have hmul := mul_lt_mul_of_pos_left hC (sq_pos_of_pos hΔ)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hΔ).ne'] at hmul
    · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
      rw [capMarginalSlope_eq_marginalPsi hΔ hφ_lt] at hC
      have hmul := mul_lt_mul_of_pos_left hC (sq_pos_of_pos hΔ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hΔ).ne'] at hmul
      exact (two_lt_marginalPsi (by linarith) (by linarith)).trans hmul
  set s := marginalPsiInv (Δ ^ 2 * C)
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := marginalPsiInv_mem hy_gt
  have hs_eq : marginalPsi s = Δ ^ 2 * C := marginalPsi_marginalPsiInv hy_gt
  have hs_gt_phi : 1 - 2 * φ < s := by
    by_cases hhalf : φ = 1 / 2
    · subst hhalf; linarith [hs_mem.1]
    · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
      rw [capMarginalSlope_eq_marginalPsi hΔ hφ_lt] at hC
      have hmul := mul_lt_mul_of_pos_left hC (sq_pos_of_pos hΔ)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hΔ).ne'] at hmul
      exact (lt_marginalPsiInv_iff (by linarith) (by linarith) hy_gt).mpr hmul
  have hd_eq : optCoordDist Δ φ C = Δ ^ 2 * (1 - s ^ 2) / 4 := by
    simp [optCoordDist, hΔ, hC, s]
  rw [hd_eq]
  have h1s2_pos : 0 < 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
  have h1s2_lt : 1 - s ^ 2 < 4 * (φ * (1 - φ)) := by
    have hlo0 : 0 ≤ 1 - 2 * φ := by linarith
    have hsq_lt : (1 - 2 * φ) ^ 2 < s ^ 2 := by nlinarith
    linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left h1s2_lt (sq_pos_of_pos hΔ)
    linarith
  · have hκ_eq : 4 * (Δ ^ 2 * (1 - s ^ 2) / 4) / Δ ^ 2 = 1 - s ^ 2 := by
      field_simp [hΔ.ne']
    rw [hκ_eq, marginalEntropyUtility_eq_marginalPsi hΔ hs_mem.1, hs_eq]
    field_simp [hΔ.ne']

private lemma optCoordDist_nonneg {Δ φ C : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) :
    0 ≤ optCoordDist Δ φ C := by
  have h1φ : 0 < 1 - φ := by linarith
  by_cases hact : 0 < Δ ∧ capMarginalSlope Δ φ < C
  · exact (optCoordDist_active_spec hact.1 hφ0 hφ_half hact.2).1.le
  · rw [optCoordDist_of_not_active hact]
    positivity

private lemma optCoordDist_le_cap {Δ φ C : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) :
    optCoordDist Δ φ C ≤ Δ ^ 2 * (φ * (1 - φ)) := by
  by_cases hact : 0 < Δ ∧ capMarginalSlope Δ φ < C
  · exact (optCoordDist_active_spec hact.1 hφ0 hφ_half hact.2).2.1.le
  · rw [optCoordDist_of_not_active hact]

private lemma optCoordDist_continuousOn {Δ φ : ℝ} (hΔ : 0 ≤ Δ) (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) :
    ContinuousOn (optCoordDist Δ φ) (Ioi (0 : ℝ)) := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · subst hΔ0
    have hconst : optCoordDist 0 φ = fun _ ↦ 0 := by
      ext C; simp [optCoordDist]
    rw [hconst]
    exact continuousOn_const
  · set C_star := capMarginalSlope Δ φ
    have hC_star_pos : 0 < C_star := capMarginalSlope_pos hΔpos hφ0 hφ_half
    have h2_le_star : 2 ≤ Δ ^ 2 * C_star := by
      by_cases hhalf : φ = 1 / 2
      · subst hhalf
        have hslope : C_star = 2 / Δ ^ 2 := by simp [C_star, capMarginalSlope]
        rw [hslope, mul_div_cancel₀ _ (sq_pos_of_pos hΔpos).ne']
      · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
        have hslope : C_star = marginalPsi (1 - 2 * φ) / Δ ^ 2 :=
          capMarginalSlope_eq_marginalPsi hΔpos hφ_lt
        rw [hslope, mul_div_cancel₀ _ (sq_pos_of_pos hΔpos).ne']
        exact (two_lt_marginalPsi (by linarith) (by linarith)).le
    let g : ℝ → ℝ := fun C ↦ Δ ^ 2 * (1 - (marginalPsiInv (Δ ^ 2 * C)) ^ 2) / 4
    have hg_cont : ContinuousOn g (Ioi C_star) := by
      intro C hC
      have hC_gt : C_star < C := mem_Ioi.mp hC
      have hy_gt : 2 < Δ ^ 2 * C := by nlinarith [sq_pos_of_pos hΔpos]
      have hmul_cont : ContinuousAt (fun t : ℝ ↦ Δ ^ 2 * t) C :=
        (continuous_const.mul continuous_id).continuousAt
      have hinv_cont : ContinuousAt (fun t : ℝ ↦ marginalPsiInv (Δ ^ 2 * t)) C :=
        (marginalPsiInv_continuousOn.continuousAt (Ioi_mem_nhds hy_gt)).comp hmul_cont
      exact (((continuousAt_const.sub (hinv_cont.pow 2)).const_mul (Δ ^ 2)).div_const
        4).continuousWithinAt
    have hg_tendsto : Filter.Tendsto g (nhdsWithin C_star (Ioi C_star))
        (nhds (Δ ^ 2 * (φ * (1 - φ)))) := by
      have hmul_t : Filter.Tendsto (fun t : ℝ ↦ Δ ^ 2 * t)
          (nhdsWithin C_star (Ioi C_star)) (nhdsWithin (Δ ^ 2 * C_star) (Ioi (Δ ^ 2 * C_star)))
            := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact ((continuous_const.mul continuous_id).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_lt_mul_of_pos_left (mem_Ioi.mp ht) (sq_pos_of_pos hΔpos)
      by_cases hhalf : φ = 1 / 2
      · subst hhalf
        have hstar_eq : Δ ^ 2 * C_star = 2 := by
          have hslope : C_star = 2 / Δ ^ 2 := by simp [C_star, capMarginalSlope]
          rw [hslope, mul_div_cancel₀ _ (sq_pos_of_pos hΔpos).ne']
        rw [hstar_eq] at hmul_t
        have hs_t : Filter.Tendsto (fun t : ℝ ↦ marginalPsiInv (Δ ^ 2 * t))
            (nhdsWithin C_star (Ioi C_star)) (nhds 0) :=
          marginalPsiInv_tendsto_two.comp hmul_t
        have hlim_eq : Δ ^ 2 * (1 - (0 : ℝ) ^ 2) / 4 = Δ ^ 2 * (1 / 2 * (1 - 1 / 2)) := by ring
        rw [← hlim_eq]
        exact (((tendsto_const_nhds.sub (hs_t.pow 2)).const_mul (Δ ^ 2)).div_const 4)
      · have hφ_lt : φ < 1 / 2 := lt_of_le_of_ne hφ_half hhalf
        have hstar_eq : Δ ^ 2 * C_star = marginalPsi (1 - 2 * φ) := by
          rw [show C_star = capMarginalSlope Δ φ from rfl,
            capMarginalSlope_eq_marginalPsi hΔpos hφ_lt,
            mul_div_cancel₀ _ (sq_pos_of_pos hΔpos).ne']
        have hgt2 : 2 < Δ ^ 2 * C_star := by
          rw [hstar_eq]; exact two_lt_marginalPsi (by linarith) (by linarith)
        have hs_t : Filter.Tendsto (fun t : ℝ ↦ marginalPsiInv (Δ ^ 2 * t))
            (nhdsWithin C_star (Ioi C_star)) (nhds (1 - 2 * φ)) := by
          have hinv_c : ContinuousAt marginalPsiInv (Δ ^ 2 * C_star) :=
            marginalPsiInv_continuousOn.continuousAt (Ioi_mem_nhds hgt2)
          have hinv_val : marginalPsiInv (Δ ^ 2 * C_star) = 1 - 2 * φ := by
            have hgt2' : 2 < marginalPsi (1 - 2 * φ) := by rwa [← hstar_eq]
            rw [hstar_eq]
            exact marginalPsi_strictMonoOn.injOn (marginalPsiInv_mem hgt2')
              ⟨by linarith, by linarith⟩ (marginalPsi_marginalPsiInv hgt2')
          rw [← hinv_val]
          exact hinv_c.tendsto.comp (hmul_t.mono_right nhdsWithin_le_nhds)
        have hlim_eq : Δ ^ 2 * (1 - (1 - 2 * φ) ^ 2) / 4 = Δ ^ 2 * (φ * (1 - φ)) := by ring
        rw [← hlim_eq]
        exact (((tendsto_const_nhds.sub (hs_t.pow 2)).const_mul (Δ ^ 2)).div_const 4)
    intro C₀ _
    rcases lt_trichotomy C₀ C_star with hlt | rfl | hgt
    · have hev : optCoordDist Δ φ =ᶠ[nhds C₀] fun _ ↦ Δ ^ 2 * (φ * (1 - φ)) := by
        filter_upwards [Iio_mem_nhds hlt] with C hC
        exact optCoordDist_of_not_active fun h ↦ not_lt_of_ge hC.le h.2
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hleft : Filter.Tendsto (optCoordDist Δ φ) (nhdsWithin C_star (Iic C_star))
          (nhds (Δ ^ 2 * (φ * (1 - φ)))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with C hC
        exact (optCoordDist_of_not_active fun h ↦ not_lt_of_ge (mem_Iic.mp hC) h.2).symm
      have hright : Filter.Tendsto (optCoordDist Δ φ) (nhdsWithin C_star (Ioi C_star))
          (nhds (Δ ^ 2 * (φ * (1 - φ)))) := by
        refine hg_tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with C hC
        simp [optCoordDist, hΔpos, C_star, mem_Ioi.mp hC, g]
      have hval : optCoordDist Δ φ C_star = Δ ^ 2 * (φ * (1 - φ)) :=
        optCoordDist_of_not_active fun h ↦ lt_irrefl _ h.2
      have hcont : ContinuousAt (optCoordDist Δ φ) C_star := by
        rw [ContinuousAt, hval, ← nhdsWithin_univ, ← Iic_union_Ioi, nhdsWithin_union]
        exact Filter.Tendsto.sup hleft hright
      exact hcont.continuousWithinAt
    · have hev : optCoordDist Δ φ =ᶠ[nhds C₀] g := by
        filter_upwards [Ioi_mem_nhds hgt] with C hC
        simp [optCoordDist, hΔpos, C_star, mem_Ioi.mp hC, g]
      exact ((hg_cont.continuousAt (Ioi_mem_nhds hgt)).congr hev.symm).continuousWithinAt

/-- **Existence of KKT-optimal step distortion allocation and multiplier (`eqn:opt_req`)**:
given channel distances $\Delta_k \ge 0$, label prior $\varphi \in (0, 1/2]$, and total distortion
budget $\tilde{D} \ge 0$ (assuming either $\sum_k \Delta_k^2 \varphi(1 - \varphi) \le \tilde{D}$
or $0 < \tilde{D}$), there exist a step allocation $(d^*_k)_{k \in \mathrm{Fin}\, m}$ and
Lagrange multiplier $C \ge 0$ satisfying every KKT optimality condition of
`kkt_global_optimal_allocation`. -/
theorem exists_kkt_optimal_allocation {m : ℕ} (Δ : Fin m → ℝ) (hΔ : ∀ k, 0 ≤ Δ k)
    {φ D_tilde : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2)
    (hfeas : (∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ)) ≤ D_tilde) ∨ 0 < D_tilde) :
    ∃ (d_opt : Fin m → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ k, 0 ≤ d_opt k) ∧
      (∀ k, d_opt k ≤ (Δ k) ^ 2 * (φ * (1 - φ))) ∧
      (∑ k : Fin m, d_opt k ≤ D_tilde) ∧
      (C = 0 → ∀ k, d_opt k = (Δ k) ^ 2 * (φ * (1 - φ))) ∧
      (0 < C →
        (∑ k : Fin m, d_opt k = D_tilde) ∧
        ∀ k, 0 < Δ k →
          0 < d_opt k ∧
          (d_opt k < (Δ k) ^ 2 * (φ * (1 - φ)) →
            marginalEntropyUtility (Δ k) (4 * d_opt k / (Δ k) ^ 2) = C) ∧
          (d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)) →
            C ≤ capMarginalSlope (Δ k) φ)) := by
  have h1φ : 0 < 1 - φ := by linarith
  by_cases hcap_sum : ∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ)) ≤ D_tilde
  · refine ⟨fun k ↦ (Δ k) ^ 2 * (φ * (1 - φ)), 0, le_rfl, ?_, fun _ ↦ le_rfl, hcap_sum,
      fun _ _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
    intro k
    positivity
  · push Not at hcap_sum
    have hDpos : 0 < D_tilde := hfeas.resolve_left (not_le.mpr hcap_sum)
    have hex_pos : ∃ k : Fin m, 0 < Δ k := by
      by_contra hall
      push Not at hall
      have hzero : ∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hΔk0 : Δ k = 0 := le_antisymm (hall k) (hΔ k)
        simp [hΔk0]
      linarith
    let posSet : Finset (Fin m) := Finset.univ.filter fun k ↦ 0 < Δ k
    have hpos_ne : posSet.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := hex_pos
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
    let minSlope : ℝ := posSet.inf' hpos_ne fun k ↦ capMarginalSlope (Δ k) φ
    have hminSlope_pos : 0 < minSlope := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      exact capMarginalSlope_pos (Finset.mem_filter.mp hk).2 hφ0 hφ_half
    let C₁ : ℝ := minSlope / 2
    have hC₁0 : 0 < C₁ := by dsimp [C₁]; linarith
    have hC₁_lt : ∀ k ∈ posSet, C₁ < capMarginalSlope (Δ k) φ := by
      intro k hk
      have hle : minSlope ≤ capMarginalSlope (Δ k) φ := Finset.inf'_le _ hk
      dsimp [C₁]
      linarith
    let S : ℝ → ℝ := fun C ↦ ∑ k : Fin m, optCoordDist (Δ k) φ C
    have hS_C₁ : S C₁ = ∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : 0 < Δ k
      · have hmem : k ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        exact optCoordDist_of_not_active fun h ↦ not_lt_of_ge (hC₁_lt k hmem).le h.2
      · exact optCoordDist_of_not_active fun h ↦ hk h.1
    let M : ℝ := ∑ k : Fin m, (Δ k) ^ 2
    have hM_pos : 0 < M := by
      obtain ⟨k₀, hk₀⟩ := hex_pos
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (Δ k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos hk₀⟩
    have hM_bound : ∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ)) ≤ M / 4 := by
      calc ∑ k : Fin m, (Δ k) ^ 2 * (φ * (1 - φ))
          ≤ ∑ k : Fin m, (Δ k) ^ 2 * (1 / 4) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg (Δ k))
            nlinarith [sq_nonneg (φ - 1 / 2)]
        _ = M / 4 := by
            rw [← Finset.sum_mul]
            ring
    let eps : ℝ := D_tilde / M
    have heps0 : 0 < eps := div_pos hDpos hM_pos
    have heps1 : eps < 1 := by
      rw [div_lt_one hM_pos]
      linarith
    let s_star : ℝ := Real.sqrt (1 - eps)
    have hs_star0 : 0 < s_star := Real.sqrt_pos.mpr (by linarith)
    have hs_star1 : s_star < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have hs_star_sq : 1 - s_star ^ 2 = eps := by
      rw [Real.sq_sqrt (by linarith)]
      ring
    let upperBound : Fin m → ℝ := fun k ↦
      max (capMarginalSlope (Δ k) φ) (marginalPsi s_star / (Δ k) ^ 2) + 1
    let C₂ : ℝ := max (C₁ + 1) (posSet.sup' hpos_ne upperBound)
    have hC₁_lt_C₂ : C₁ < C₂ := by
      have : C₁ + 1 ≤ C₂ := le_max_left _ _
      linarith
    have hS_C₂ : S C₂ < D_tilde := by
      have hpos_term_lt : ∀ k ∈ posSet, optCoordDist (Δ k) φ C₂ < (Δ k) ^ 2 * eps := by
        intro k hmem
        have hΔpos : 0 < Δ k := (Finset.mem_filter.mp hmem).2
        have hub : upperBound k ≤ C₂ :=
          (Finset.le_sup' upperBound hmem).trans (le_max_right _ _)
        have hslope_lt : capMarginalSlope (Δ k) φ < C₂ := by
          have : capMarginalSlope (Δ k) φ ≤ max (capMarginalSlope (Δ k) φ)
              (marginalPsi s_star / (Δ k) ^ 2) := le_max_left _ _
          dsimp [upperBound] at hub
          linarith
        have hpsi_lt : marginalPsi s_star < (Δ k) ^ 2 * C₂ := by
          have hle : marginalPsi s_star / (Δ k) ^ 2 ≤ max (capMarginalSlope (Δ k) φ)
              (marginalPsi s_star / (Δ k) ^ 2) := le_max_right _ _
          have hlt_div : marginalPsi s_star / (Δ k) ^ 2 < C₂ := by
            dsimp [upperBound] at hub
            linarith
          rw [div_lt_iff₀ (sq_pos_of_pos hΔpos)] at hlt_div
          linarith
        have hy_gt : 2 < (Δ k) ^ 2 * C₂ :=
          (two_lt_marginalPsi hs_star0 hs_star1).trans hpsi_lt
        have hs_gt : s_star < marginalPsiInv ((Δ k) ^ 2 * C₂) :=
          (lt_marginalPsiInv_iff hs_star0 hs_star1 hy_gt).mpr hpsi_lt
        have hinv_lt1 : marginalPsiInv ((Δ k) ^ 2 * C₂) < 1 :=
          (marginalPsiInv_mem hy_gt).2
        have hd_eq : optCoordDist (Δ k) φ C₂ =
            (Δ k) ^ 2 * (1 - (marginalPsiInv ((Δ k) ^ 2 * C₂)) ^ 2) / 4 := by
          simp [optCoordDist, hΔpos, hslope_lt]
        rw [hd_eq]
        have hsq_lt : 1 - (marginalPsiInv ((Δ k) ^ 2 * C₂)) ^ 2 < eps := by
          rw [← hs_star_sq]
          nlinarith [hs_star0, hs_gt, hinv_lt1]
        have hmul := mul_lt_mul_of_pos_left hsq_lt (sq_pos_of_pos hΔpos)
        have heps_nonneg : 0 ≤ (Δ k) ^ 2 * eps := mul_nonneg (sq_nonneg _) heps0.le
        linarith
      have hterm_le : ∀ k : Fin m, optCoordDist (Δ k) φ C₂ ≤ (Δ k) ^ 2 * eps := by
        intro k
        rcases eq_or_lt_of_le (hΔ k) with hΔ0 | hΔpos
        · have h0 : Δ k = 0 := hΔ0.symm
          simp [optCoordDist, h0]
        · exact (hpos_term_lt k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hΔpos⟩)).le
      obtain ⟨k₀, hk₀⟩ := hex_pos
      have hsum_lt : S C₂ < ∑ k : Fin m, (Δ k) ^ 2 * eps :=
        Finset.sum_lt_sum (fun k _ ↦ hterm_le k)
          ⟨k₀, Finset.mem_univ k₀, hpos_term_lt k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
            hk₀⟩)⟩
      have hsum_eq : ∑ k : Fin m, (Δ k) ^ 2 * eps = D_tilde := by
        rw [← Finset.sum_mul]
        dsimp [M, eps]
        exact mul_div_cancel₀ D_tilde hM_pos.ne'
      linarith
    have hS_cont : ContinuousOn S (Icc C₁ C₂) := by
      have hsub : Icc C₁ C₂ ⊆ Ioi (0 : ℝ) := fun C hC ↦ hC₁0.trans_le hC.1
      have hsum : ∀ s : Finset (Fin m),
          ContinuousOn (fun C ↦ ∑ k ∈ s, optCoordDist (Δ k) φ C) (Ioi (0 : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          refine ((optCoordDist_continuousOn (hΔ a) hφ0 hφ_half).add ih).congr fun C _ ↦ ?_
          simp [Finset.sum_insert ha]
      exact (hsum Finset.univ).mono hsub
    obtain ⟨C, hC_mem, hS_eq⟩ := intermediate_value_Ioo' hC₁_lt_C₂.le hS_cont
      ⟨hS_C₂, by linarith [hS_C₁]⟩
    have hCpos : 0 < C := hC₁0.trans hC_mem.1
    refine ⟨fun k ↦ optCoordDist (Δ k) φ C, C, hCpos.le,
      fun k ↦ optCoordDist_nonneg hφ0 hφ_half,
      fun k ↦ optCoordDist_le_cap hφ0 hφ_half,
      hS_eq.le,
      fun h0 ↦ absurd h0 hCpos.ne',
      fun _ ↦ ⟨hS_eq, fun k hΔk ↦ ?_⟩⟩
    dsimp only
    by_cases hact : capMarginalSlope (Δ k) φ < C
    · obtain ⟨hpos, hlt, hstat⟩ := optCoordDist_active_spec hΔk hφ0 hφ_half hact
      exact ⟨hpos, fun _ ↦ hstat, fun hsat ↦ absurd hsat (ne_of_lt hlt)⟩
    · have hnot : ¬(0 < Δ k ∧ capMarginalSlope (Δ k) φ < C) := fun h ↦ hact h.2
      rw [optCoordDist_of_not_active hnot]
      have hcap_pos : 0 < (Δ k) ^ 2 * (φ * (1 - φ)) := by positivity
      exact ⟨hcap_pos, fun hlt ↦ absurd hlt (lt_irrefl _), fun _ ↦ le_of_not_gt hact⟩

/-- **Non-degenerate active-interior witness for KKT optimal allocation (`eqn:opt_req`)**:
for $m = 2$, $\Delta = (1, 1)$, $\varphi = 1/4$, and $\tilde{D} = 3/16$, the symmetric interior
allocation $d^* = (3/32, 3/32)$ with multiplier $C = \mathrm{marginalEntropyUtility}(1, 3/8) > 0$
satisfies every hypothesis of `kkt_global_optimal_allocation`. -/
theorem kkt_optimal_allocation_nondegenerate_witness :
    let Δ : Fin 2 → ℝ := ![1, 1]
    let φ : ℝ := 1 / 4
    let D_tilde : ℝ := 3 / 16
    let d_opt : Fin 2 → ℝ := ![3 / 32, 3 / 32]
    let C : ℝ := marginalEntropyUtility 1 (3 / 8)
    0 < C ∧
    (∀ k, 0 ≤ Δ k) ∧
    (∀ k, 0 ≤ d_opt k) ∧
    (∀ k, d_opt k ≤ (Δ k) ^ 2 * (φ * (1 - φ))) ∧
    (∑ k : Fin 2, d_opt k ≤ D_tilde) ∧
    (C = 0 → ∀ k, d_opt k = (Δ k) ^ 2 * (φ * (1 - φ))) ∧
    (0 < C →
      (∑ k : Fin 2, d_opt k = D_tilde) ∧
      ∀ k, 0 < Δ k →
        0 < d_opt k ∧
        (d_opt k < (Δ k) ^ 2 * (φ * (1 - φ)) →
          marginalEntropyUtility (Δ k) (4 * d_opt k / (Δ k) ^ 2) = C) ∧
        (d_opt k = (Δ k) ^ 2 * (φ * (1 - φ)) →
          C ≤ capMarginalSlope (Δ k) φ)) := by
  intro Δ φ D_tilde d_opt C
  have hCpos : 0 < C := marginalEntropyUtility_pos zero_lt_one (by norm_num) (by norm_num)
  refine ⟨hCpos, ?_, ?_, ?_, ?_, fun h0 ↦ absurd h0 hCpos.ne', fun _ ↦ ⟨?_, ?_⟩⟩
  · intro k; fin_cases k <;> norm_num [Δ]
  · intro k; fin_cases k <;> norm_num [d_opt]
  · intro k; fin_cases k <;> norm_num [Δ, φ, d_opt]
  · norm_num [Fin.sum_univ_two, d_opt, D_tilde]
  · norm_num [Fin.sum_univ_two, d_opt, D_tilde]
  · intro k _
    fin_cases k <;> refine ⟨by norm_num [d_opt], fun _ ↦ ?_, fun hsat ↦ ?_⟩
    · norm_num [Δ, d_opt, C]
    · norm_num [Δ, φ, d_opt] at hsat
    · norm_num [Δ, d_opt, C]
    · norm_num [Δ, φ, d_opt] at hsat

end MultiStepAllocation

end Papers.arxiv_2301_04130
