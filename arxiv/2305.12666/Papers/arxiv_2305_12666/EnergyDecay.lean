module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.MultiplierBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ikehata's `L²` Bound `(2.12)` and Main Energy Decay Theorems `1.1` and `1.2`

Formalization of Lemma 2.4 (`\label{c17}`, proved unconditionally via the `H²(ℝ)` time-integrated
solution `w(t) = ∫₀ᵗ u(s) ds`), the unified polynomial energy decay estimate combining
`(2.11)`, Lemma 2.4, and Lemma 2.5, Main
Theorem 1.1 (`\label{c21}`, subcritical `0 ≤ α < 1` decay `O(t⁻²)`), Main Theorem 1.2
(`\label{c21-1}`, critical `α = 1` decay `O(t^{-a₁ + δ})` for `0 < a₁ ≤ 2` and `O(t⁻²)` for
`a₁ > 2`), and non-degenerate Section 1 benchmark instantiations.

## Main declarations

* `Papers.arxiv_2305_12666.ikehataJ0Sq`: initial weighted energy quantity `J₀²` from `(2.12)`.
* `Papers.arxiv_2305_12666.ikehata_l2_damping_bound`: Lemma 2.4, `L²` and
  space-time damping bound `‖u(t)‖² + ∫₀ᵗ ∫_ℝ a(x) u(s, x)² dx ds ≤ J₀²`.
* `Papers.arxiv_2305_12666.theorem_1_1`: Main Theorem 1.1.
* `Papers.arxiv_2305_12666.theorem_1_2_part1`: Main Theorem 1.2 (`\label{c21-1}`, part `(1)`).
* `Papers.arxiv_2305_12666.theorem_1_2_part2`: Main Theorem 1.2 (`\label{c21-1}`, part `(2)`).

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Sections 1, 2, and 3):
  - Lemma 2.4: `ikehata_l2_damping_bound`.
  - Theorem 1.1: `theorem_1_1`.
  - Theorem 1.2: `theorem_1_2_part1` and `theorem_1_2_part2`.
  - Section 1 Example potentials `V₀ e^{-x²}`, `V₀ (1 + x²)^{-μ/2}`, `V₀`:
    `benchmark_gaussian_subcritical`, `benchmark_algebraic_critical_le_two`, and
    `benchmark_kleinGordon_critical_gt_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

/-! ### 1. Lemma 2.4: Ikehata's `J₀²` bound -/

/-- Bochner integrability of `x ↦ (u₁(x) + a(x) u₀(x))² / V(x)` under `(A.1)`, `(A.2)`, and
compact initial support `(1.2)`. -/
theorem integrable_div_potential_sq {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) :
    Integrable (fun x : ℝ ↦ (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x) (volume : Measure ℝ) := by
  let R₀ : ℝ := max R 0
  obtain ⟨v₀, hv₀_pos, hv₀⟩ := hV.exists_pos_lower_bound_on_closedBall R₀
  let g : Lp ℝ 2 (volume : Measure ℝ) := u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)
  have hg_ae : ∀ᵐ x ∂(volume : Measure ℝ), g x = u₁ x + a x * h1ValueL u₀ x := by
    filter_upwards [Lp.coeFn_add u₁ (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)),
      lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL u₀), dampingLpTop_ae a ha] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  refine (((Lp.memLp g).integrable_sq).const_mul v₀⁻¹).mono'
    ((((Lp.aestronglyMeasurable u₁).add
      (ha.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (h1ValueL u₀)))).pow 2).mul
      (hV.continuous.inv₀ fun x ↦ (hV.pos x).ne').aestronglyMeasurable) ?_
  filter_upwards [hg_ae, hsupp.ae_h1ValueL_eq_zero, (hasInitialSupportInBall_iff_ae.mp hsupp).2]
    with x hxg hu0x hu1x
  rw [Real.norm_eq_abs, abs_div, abs_sq, abs_of_pos (hV.pos x)]
  rcases le_or_gt |x| R₀ with hle | hgt
  · rw [← hxg]
    have hV_ge : v₀ ≤ V x := hv₀ x hle
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hv₀_pos hV_ge).trans_eq
      (by rw [div_eq_mul_inv, mul_comm])
  · have hR_lt : R < |x| := lt_of_le_of_lt (le_max_left R 0) hgt
    rw [hu0x hR_lt, hu1x hR_lt, mul_zero, add_zero, sq, zero_mul, zero_div]
    exact mul_nonneg (inv_nonneg.mpr hv₀_pos.le) (sq_nonneg _)

/-- Ikehata's initial weighted energy constant
`J₀² = ‖u₀‖_{L²}² + ∫_ℝ (u₁(x) + a(x) u₀(x))² / V(x) dx` from `(2.12)`. -/
def ikehataJ0Sq (V a : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  ‖h1ValueL u₀‖ ^ 2 + ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x

theorem ikehataJ0Sq_def (V a : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    ikehataJ0Sq V a u₀ u₁ =
      ‖h1ValueL u₀‖ ^ 2 + ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x := (rfl)

@[simp, grind =] theorem ikehataJ0Sq_apply (V a : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    ikehataJ0Sq V a u₀ u₁ =
      ‖h1ValueL u₀‖ ^ 2 + ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x := (rfl)

/-- Nonnegativity of `J₀²` under `(A.2)`. -/
theorem ikehataJ0Sq_nonneg {V a : ℝ → ℝ} (hV : IsMonotonePotential V)
    (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    0 ≤ ikehataJ0Sq V a u₀ u₁ := by
  rw [ikehataJ0Sq_apply]
  have hint_nn : 0 ≤ ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hV.nonneg x)
  positivity

private lemma inner_potential_symm {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪lpInftyMulL2 (potentialLpTop V hV) f, g⟫_ℝ = ⟪lpInftyMulL2 (potentialLpTop V hV) g, f⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) f,
    lpInftyMulL2_ae (potentialLpTop V hV) g, potentialLpTop_ae V hV] with x h1 h2 h3
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2, h3]; ring

private def ikehataTimeInt (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (s : ℝ) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  ∫ τ in (0 : ℝ)..s, u τ.toNNReal

private def ikehataLyapunov (V a : ℝ → ℝ) (hV : IsMonotonePotential V)
    {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ))
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (⟪h1ValueL (u s.toNNReal), h1ValueL (u s.toNNReal)⟫_ℝ +
    ⟪h1DerivL (ikehataTimeInt u s), h1DerivL (ikehataTimeInt u s)⟫_ℝ +
    ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (ikehataTimeInt u s)),
      h1ValueL (ikehataTimeInt u s)⟫_ℝ) +
  (∫ τ in (0 : ℝ)..s, ∫ x : ℝ, a x * (h1ValueL (u τ.toNNReal) x) ^ 2) -
  ⟪u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀), h1ValueL (ikehataTimeInt u s)⟫_ℝ

private lemma ikehataLyapunov_deriv_eq_zero {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) *
        (⟪h1ValueL (u r.toNNReal), waveTimeDeriv u r.toNNReal⟫_ℝ +
          ⟪waveTimeDeriv u r.toNNReal, h1ValueL (u r.toNNReal)⟫_ℝ +
        (⟪h1DerivL (ikehataTimeInt u r), h1DerivL (u r.toNNReal)⟫_ℝ +
          ⟪h1DerivL (u r.toNNReal), h1DerivL (ikehataTimeInt u r)⟫_ℝ) +
        (⟪(⇑(lpInftyMulL2 (potentialLpTop V hV)) ∘ fun s ↦ h1ValueL (ikehataTimeInt u s)) r,
            h1ValueL (u r.toNNReal)⟫_ℝ +
          ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (u r.toNNReal)),
            h1ValueL (ikehataTimeInt u r)⟫_ℝ)) +
      (∫ x : ℝ, a x * (h1ValueL (u r.toNNReal) x) ^ 2) -
      (⟪u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀), h1ValueL (u r.toNNReal)⟫_ℝ +
        ⟪0, h1ValueL (ikehataTimeInt u r)⟫_ℝ) = 0 := by
  obtain ⟨w₂, hw₂, hsec⟩ := hu.exists_h2_timeIntegral hV ha r.toNNReal
  rw [Real.coe_toNNReal r hr] at hw₂ hsec
  have hw2_deriv : h2DerivL w₂ = h1DerivL (ikehataTimeInt u r) :=
    (h2DerivL_apply w₂).trans (congrArg h1DerivL hw₂)
  have h_ibp : ⟪h1DerivL (ikehataTimeInt u r), h1DerivL (u r.toNNReal)⟫_ℝ =
      -⟪h2SecondDerivL w₂, h1ValueL (u r.toNNReal)⟫_ℝ := by
    rw [← hw2_deriv, inner_h2SecondDerivL_eq_neg_inner, neg_neg]
  have h_ibp2 : ⟪h1DerivL (u r.toNNReal), h1DerivL (ikehataTimeInt u r)⟫_ℝ =
      -⟪h2SecondDerivL w₂, h1ValueL (u r.toNNReal)⟫_ℝ :=
    (real_inner_comm _ _).trans h_ibp
  have hdamp_r : (∫ x : ℝ, a x * (h1ValueL (u r.toNNReal) x) ^ 2) =
      ⟪lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u r.toNNReal)),
        h1ValueL (u r.toNNReal)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL (u r.toNNReal)),
      dampingLpTop_ae a ha] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2]; ring
  have hsec' : h2SecondDerivL w₂ =
      waveTimeDeriv u r.toNNReal - u₁ +
        lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (ikehataTimeInt u r)) +
        lpInftyMulL2 (dampingLpTop a ha) (h1ValueL (u r.toNNReal) - h1ValueL u₀) := hsec
  dsimp only [Function.comp_apply]
  rw [inner_potential_symm hV (h1ValueL (u r.toNNReal)) (h1ValueL (ikehataTimeInt u r)),
    h_ibp, h_ibp2, hsec', hdamp_r]
  simp only [map_sub, inner_zero_left, inner_add_left, inner_sub_left]
  rw [real_inner_comm (h1ValueL (u r.toNNReal)) (waveTimeDeriv u r.toNNReal)]
  ring

private lemma exists_abs_damping_le {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : ∃ a₂ > 0, ∀ x : ℝ, |a x| ≤ a₂ := by
  obtain ⟨a₂, ha₂_pos, ha_bd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  exact ⟨a₂, ha₂_pos, fun x ↦ by
    rw [abs_of_nonneg (ha.nonneg x)]
    exact (ha_bd x).2.trans (div_le_self ha₂_pos.le
      (Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg))⟩

private lemma continuous_damping_integral_sq {V a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) :
    Continuous (fun s : ℝ ↦ ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2) := by
  obtain ⟨a₂, ha₂_pos, ha_le⟩ := exists_abs_damping_le ha
  have hcont_val : Continuous (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) :=
    h1ValueL.continuous.comp (hu.continuous.comp continuous_real_toNNReal)
  simpa only [sq, mul_assoc] using continuous_integral_weight_mul_L2 ha.continuous.measurable
    ha₂_pos.le ha_le hcont_val hcont_val

private lemma ikehataLyapunov_hasDerivWithinAt {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (ikehataLyapunov V a hV ha u₀ u₁ u) 0 (Set.Ici 0) r := by
  have hcont_u : Continuous (fun s : ℝ ↦ u s.toNNReal) :=
    hu.continuous.comp continuous_real_toNNReal
  have hcont_damp := continuous_damping_integral_sq ha hu
  have hdw : HasDerivAt (ikehataTimeInt u) (u r.toNNReal) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont_u.intervalIntegrable 0 r)
      (hcont_u.stronglyMeasurableAtFilter volume (𝓝 r)) hcont_u.continuousAt
  have hdw_val : HasDerivAt (fun s : ℝ ↦ h1ValueL (ikehataTimeInt u s))
      (h1ValueL (u r.toNNReal)) r :=
    h1ValueL.hasFDerivAt.comp_hasDerivAt r hdw
  have hdw_der : HasDerivAt (fun s : ℝ ↦ h1DerivL (ikehataTimeInt u s))
      (h1DerivL (u r.toNNReal)) r :=
    h1DerivL.hasFDerivAt.comp_hasDerivAt r hdw
  have hdu : HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal))
      (waveTimeDeriv u r.toNNReal) (Set.Ici 0) r := by
    have hd := hu.hasDerivWithinAt_waveTimeDeriv r.toNNReal
    rwa [Real.coe_toNNReal r hr] at hd
  have hd1 := HasDerivWithinAt.inner (𝕜 := ℝ) hdu hdu
  have hd2 := (HasDerivAt.inner (𝕜 := ℝ) hdw_der hdw_der).hasDerivWithinAt (s := Set.Ici 0)
  have hd3 := ((HasDerivAt.inner (𝕜 := ℝ)
    ((lpInftyMulL2 (potentialLpTop V hV)).hasFDerivAt.comp_hasDerivAt r hdw_val)
    hdw_val).hasDerivWithinAt (s := Set.Ici 0))
  have hd4 := (intervalIntegral.integral_hasDerivAt_right
    (hcont_damp.intervalIntegrable 0 r) (hcont_damp.stronglyMeasurableAtFilter volume (𝓝 r))
    hcont_damp.continuousAt).hasDerivWithinAt (s := Set.Ici 0)
  have hd5 := (HasDerivAt.inner (𝕜 := ℝ)
    (hasDerivAt_const r (u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)))
    hdw_val).hasDerivWithinAt (s := Set.Ici 0)
  exact (((((hd1.add hd2).add hd3).const_mul (1 / 2 : ℝ)).add hd4).sub hd5).congr_deriv
    (ikehataLyapunov_deriv_eq_zero hV ha hu hr)

private lemma ikehataLyapunov_continuous {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (u₀ : W1p (volume : Measure ℝ) ⊤ 2) (u₁ : Lp ℝ 2 (volume : Measure ℝ))
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) :
    Continuous (ikehataLyapunov V a hV ha u₀ u₁ u) := by
  have hcont_u : Continuous (fun s : ℝ ↦ u s.toNNReal) :=
    hu.continuous.comp continuous_real_toNNReal
  have hcont_val : Continuous (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) :=
    h1ValueL.continuous.comp hcont_u
  have hcont_damp := continuous_damping_integral_sq ha hu
  have hdw_cont : Continuous (ikehataTimeInt u) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcont_u.intervalIntegrable a b) 0
  have c1 : Continuous (fun r : ℝ ↦ ⟪h1ValueL (u r.toNNReal), h1ValueL (u r.toNNReal)⟫_ℝ) :=
    Continuous.inner hcont_val hcont_val
  have c2 : Continuous (fun r : ℝ ↦
      ⟪h1DerivL (ikehataTimeInt u r), h1DerivL (ikehataTimeInt u r)⟫_ℝ) :=
    Continuous.inner (h1DerivL.continuous.comp hdw_cont) (h1DerivL.continuous.comp hdw_cont)
  have c3 : Continuous (fun r : ℝ ↦
      ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (ikehataTimeInt u r)),
        h1ValueL (ikehataTimeInt u r)⟫_ℝ) :=
    Continuous.inner ((lpInftyMulL2 (potentialLpTop V hV)).continuous.comp
      (h1ValueL.continuous.comp hdw_cont)) (h1ValueL.continuous.comp hdw_cont)
  have c4 : Continuous (fun r : ℝ ↦
      ∫ s in (0 : ℝ)..r, ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcont_damp.intervalIntegrable a b) 0
  have c5 : Continuous (fun r : ℝ ↦
      ⟪u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀),
        h1ValueL (ikehataTimeInt u r)⟫_ℝ) :=
    Continuous.inner continuous_const (h1ValueL.continuous.comp hdw_cont)
  exact (((c1.add c2).add c3).const_mul (1 / 2 : ℝ)).add c4 |>.sub c5

private lemma ikehataLyapunov_le_zero {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (T : ℝ≥0) :
    ikehataLyapunov V a hV ha u₀ u₁ u (T : ℝ) ≤ (1 / 2 : ℝ) * ‖h1ValueL u₀‖ ^ 2 := by
  have hΦ_diff : DifferentiableOn ℝ (ikehataLyapunov V a hV ha u₀ u₁ u)
      (interior (Set.Icc (0 : ℝ) (T : ℝ))) := by
    rw [interior_Icc]
    intro r hr
    exact (((ikehataLyapunov_hasDerivWithinAt hV ha hu hr.1.le).mono Ioi_subset_Ici_self).hasDerivAt
      (Ioi_mem_nhds hr.1)).differentiableAt.differentiableWithinAt
  have hΦ_nonpos : ∀ r ∈ interior (Set.Icc (0 : ℝ) (T : ℝ)),
      deriv (ikehataLyapunov V a hV ha u₀ u₁ u) r ≤ 0 := by
    rw [interior_Icc]
    intro r hr
    rw [(((ikehataLyapunov_hasDerivWithinAt hV ha hu hr.1.le).mono Ioi_subset_Ici_self).hasDerivAt
      (Ioi_mem_nhds hr.1)).deriv]
  have hΦ_le := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (T : ℝ))
    (ikehataLyapunov_continuous hV ha u₀ u₁ hu).continuousOn hΦ_diff hΦ_nonpos
    (Set.left_mem_Icc.mpr T.coe_nonneg) (Set.right_mem_Icc.mpr T.coe_nonneg) T.coe_nonneg
  have hΦ_0 : ikehataLyapunov V a hV ha u₀ u₁ u 0 = (1 / 2 : ℝ) * ‖h1ValueL u₀‖ ^ 2 := by
    have hw0 : ikehataTimeInt u 0 = 0 := intervalIntegral.integral_same
    dsimp only [ikehataLyapunov]
    rw [hw0, map_zero, map_zero, inner_zero_left, inner_zero_right, inner_zero_right,
      intervalIntegral.integral_same, Real.toNNReal_zero, hu.apply_zero,
      real_inner_self_eq_norm_sq]
    ring
  linarith only [hΦ_le, hΦ_0]

/-- Lemma 2.4: for any weak solution `u` of `(1.1)` under `(A.1)` and `(A.2)`
with compactly supported initial data `(1.2)`,
`‖u(T)‖_{L²}² + ∫₀ᵀ ∫_ℝ a(x) u(s, x)² dx ds ≤ J₀²` for every `T ≥ 0`. -/
theorem ikehata_l2_damping_bound {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    (T : ℝ≥0) :
    ‖h1ValueL (u T)‖ ^ 2 +
      ∫ s in (0 : ℝ)..(T : ℝ), ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2 ≤
        ikehataJ0Sq V a u₀ u₁ := by
  have hΦ_le_zero := ikehataLyapunov_le_zero hV ha hu T
  have hpot_T : ⟪lpInftyMulL2 (potentialLpTop V hV) (h1ValueL (ikehataTimeInt u (T : ℝ))),
      h1ValueL (ikehataTimeInt u (T : ℝ))⟫_ℝ =
      ∫ x : ℝ, V x * (h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (potentialLpTop V hV) (h1ValueL (ikehataTimeInt u (T : ℝ))),
      potentialLpTop_ae V hV] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2]; ring
  have hg₀_T : ⟪u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀),
      h1ValueL (ikehataTimeInt u (T : ℝ))⟫_ℝ =
      ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) * h1ValueL (ikehataTimeInt u (T : ℝ)) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁ (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)),
      lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL u₀), dampingLpTop_ae a ha] with x hx1 hx2 hx3
    rw [RCLike.inner_apply, conj_trivial, hx1, Pi.add_apply, hx2, hx3]; ring
  have hyoung_int : ∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) * h1ValueL (ikehataTimeInt u (T : ℝ)) x ≤
      (1 / 2 : ℝ) * (∫ x : ℝ, (u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x) +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2) := by
    have hV_w_int := integrable_potential_mul_sq hV (h1ValueL (ikehataTimeInt u (T : ℝ)))
    have hdiv_int := integrable_div_potential_sq hV ha hsupp
    have hprod_int : Integrable (fun x : ℝ ↦
        (u₁ x + a x * h1ValueL u₀ x) * h1ValueL (ikehataTimeInt u (T : ℝ)) x) volume :=
      (Lp.memLp (u₁ + lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀))).integrable_mul
        (Lp.memLp (h1ValueL (ikehataTimeInt u (T : ℝ)))) |>.congr
        (by
          filter_upwards [Lp.coeFn_add u₁ (lpInftyMulL2 (dampingLpTop a ha) (h1ValueL u₀)),
            lpInftyMulL2_ae (dampingLpTop a ha) (h1ValueL u₀), dampingLpTop_ae a ha]
            with x hx1 hx2 hx3
          rw [Pi.mul_apply, hx1, Pi.add_apply, hx2, hx3])
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hdiv_int.const_mul _) (hV_w_int.const_mul _)]
    refine integral_mono hprod_int ((hdiv_int.const_mul _).add (hV_w_int.const_mul _)) fun x ↦ ?_
    have hVx : 0 < V x := hV.pos x
    have hsq : 0 ≤ (u₁ x + a x * h1ValueL u₀ x -
        V x * h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2 := sq_nonneg _
    have h1 : (u₁ x + a x * h1ValueL u₀ x) * h1ValueL (ikehataTimeInt u (T : ℝ)) x * V x ≤
        (1 / 2 : ℝ) * ((u₁ x + a x * h1ValueL u₀ x) ^ 2 +
          (V x * h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2) := by nlinarith
    rw [← le_div_iff₀ hVx] at h1
    have hne : V x ≠ 0 := hVx.ne'
    calc (u₁ x + a x * h1ValueL u₀ x) * h1ValueL (ikehataTimeInt u (T : ℝ)) x
        ≤ ((1 / 2 : ℝ) * ((u₁ x + a x * h1ValueL u₀ x) ^ 2 +
            (V x * h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2)) / V x := h1
      _ = (1 / 2 : ℝ) * ((u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x) +
            (1 / 2 : ℝ) * (V x * (h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2) *
              (V x / V x) := by ring
      _ = (1 / 2 : ℝ) * ((u₁ x + a x * h1ValueL u₀ x) ^ 2 / V x) +
            (1 / 2 : ℝ) * (V x * (h1ValueL (ikehataTimeInt u (T : ℝ)) x) ^ 2) := by
          rw [div_self hne, mul_one]
  dsimp only [ikehataLyapunov] at hΦ_le_zero
  rw [Real.toNNReal_coe, real_inner_self_eq_norm_sq, hpot_T, hg₀_T] at hΦ_le_zero
  rw [ikehataJ0Sq_apply]
  have hderiv_nonneg :
      0 ≤ ⟪h1DerivL (ikehataTimeInt u (T : ℝ)), h1DerivL (ikehataTimeInt u (T : ℝ))⟫_ℝ :=
    real_inner_self_nonneg
  have hdamp_nonneg :
      0 ≤ ∫ (τ : ℝ) in 0..(T : ℝ), ∫ (x : ℝ), a x * (h1ValueL (u τ.toNNReal) x) ^ 2 :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun τ _ ↦
      integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
  linarith only [hΦ_le_zero, hyoung_int, hderiv_nonneg, hdamp_nonneg]

/-! ### 2. Unified polynomial energy decay from `multiplierG_le_of_params` -/

private lemma hasInitialSupportInBall_max_zero {R : ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) :
    HasInitialSupportInBall (max R 0) u₀ u₁ :=
  hasInitialSupportInBall_iff_ae.mpr
    ⟨(hasInitialSupportInBall_iff_ae.mp hsupp).1.mono fun _ hx hgt ↦
       hx (lt_of_le_of_lt (le_max_left R 0) hgt),
     (hasInitialSupportInBall_iff_ae.mp hsupp).2.mono fun _ hx hgt ↦
       hx (lt_of_le_of_lt (le_max_left R 0) hgt)⟩

private lemma energy_decay_of_theta_params {V a : ℝ → ℝ}
    (hV : IsMonotonePotential V) {α a₁ R : ℝ} (ha : IsEffectiveDamping a α a₁)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (hsupp : HasInitialSupportInBall R u₀ u₁)
    {ε₁ ε₂ ε₃ k C₃ θ t₀ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hk : 0 < k) (hC₃ : 0 < C₃) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2)
    (ht₀_ge : 1 ≤ t₀) (ht₀_half : 2 * ε₃ ≤ ε₁ * (1 + t₀))
    (hparams : ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
      (∀ x : ℝ, |x| ≤ max R 0 + 1 + (t : ℝ) →
        0 ≤ multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k (t : ℝ) x) ∧
      (∀ x : ℝ, |x| ≤ max R 0 + 1 + (t : ℝ) →
        -multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) (t : ℝ) x ≤ C₃ * a x)) :
    ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-θ) := by
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hsupp₀ : HasInitialSupportInBall R₀ u₀ u₁ := hasInitialSupportInBall_max_zero hsupp
  let t₀NN : ℝ≥0 := t₀.toNNReal
  have ht₀_coe : (t₀NN : ℝ) = t₀ := Real.coe_toNNReal t₀ (by linarith)
  let J₀ : ℝ := ikehataJ0Sq V a u₀ u₁
  have hJ₀_nn : 0 ≤ J₀ := ikehataJ0Sq_nonneg hV u₀ u₁
  let G₀ : ℝ := max 0 (multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) u t₀NN)
  let K₀ : ℝ := G₀ + C₃ * J₀ + (4 * ε₂ ^ 2 / ε₁ + ε₂ * |θ - 1|) * J₀
  have hK₀_nn : 0 ≤ K₀ := by
    have : 0 ≤ G₀ := le_max_left _ _
    positivity
  let C : ℝ := max 1 (max (2 * K₀ / ε₁) (dampedWaveEnergy V u 0 * (1 + t₀) ^ θ))
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  rcases le_or_gt (t : ℝ) t₀ with hle | hgt
  · have hE_le0 : dampedWaveEnergy V u t ≤ dampedWaveEnergy V u 0 :=
      hu.dampedWaveEnergy_le_zero hV ha t
    have hpow_le : (1 + (t : ℝ)) ^ θ ≤ (1 + t₀) ^ θ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hθ_pos.le
    have hmul := mul_le_mul_of_nonneg_left hpow_le (dampedWaveEnergy_nonneg hV u 0)
    have hC_ge : dampedWaveEnergy V u 0 * (1 + t₀) ^ θ ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hpos_pow : 0 < (1 + (t : ℝ)) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
    rw [Real.rpow_neg (by positivity)]
    calc dampedWaveEnergy V u t ≤ dampedWaveEnergy V u 0 := hE_le0
      _ = (dampedWaveEnergy V u 0 * (1 + (t : ℝ)) ^ θ) * ((1 + (t : ℝ)) ^ θ)⁻¹ := by
          field_simp [hpos_pow.ne']
      _ ≤ (dampedWaveEnergy V u 0 * (1 + t₀) ^ θ) * ((1 + (t : ℝ)) ^ θ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos_pow.le)
      _ ≤ C * ((1 + (t : ℝ)) ^ θ)⁻¹ :=
          mul_le_mul_of_nonneg_right hC_ge (inv_nonneg.mpr hpos_pow.le)
  · have ht₀_le_t : t₀NN ≤ t := NNReal.coe_le_coe.mp (by rw [ht₀_coe]; exact hgt.le)
    have hG_bd := multiplierG_le_of_params hV ha hu hsupp₀ hR₀ hk ht₀_le_t
      (fun s hs1 _ ↦ hparams s (by rwa [← ht₀_coe]))
    rw [multiplierG_eq_four_terms hV ha (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ)
      (fun s ↦ by rw [thetaH_def]; exact (continuous_const.mul continuous_cutoffXPhi).measurable)
      (fun s ↦ ⟨|thetaG ε₃ θ s|, fun x ↦ by
        rw [thetaH_apply, thetaG_apply, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x)⟩) u t] at hG_bd
    have hhalf := half_thetaF_energy_le (θ := θ) hV u hε₁ hε₃
      (ht₀_half.trans (mul_le_mul_of_nonneg_left (by linarith) hε₁.le))
    have h_l2_J₀ := ikehata_l2_damping_bound hV ha hu hsupp t
    have hu_norm_sq : ‖h1ValueL (u t)‖ ^ 2 ≤ J₀ := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2 :=
        intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦
          integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
      dsimp only [J₀]; linarith
    have hdamp_tail_le :
        (∫ s in (t₀NN : ℝ)..(t : ℝ), ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2) ≤ J₀ := by
      have hcont_d := continuous_damping_integral_sq ha hu
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
        (hcont_d.intervalIntegrable 0 (t₀NN : ℝ))
        (hcont_d.intervalIntegrable (t₀NN : ℝ) (t : ℝ))
      have hhead_nn : 0 ≤ ∫ s in (0 : ℝ)..(t₀NN : ℝ),
          ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2 :=
        intervalIntegral.integral_nonneg t₀NN.coe_nonneg fun s _ ↦
          integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _)
      dsimp only [J₀]; linarith [sq_nonneg ‖h1ValueL (u t)‖]
    have ht1_pos : 0 < 1 + (t : ℝ) := by positivity
    have hpow_m2_le1 : (1 + (t : ℝ)) ^ (θ - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hcs_cross : |∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x| ≤
        ‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖ := by
      have h1 := abs_integral_weight_mul_le measurable_const zero_le_one
        (fun _ : ℝ ↦ by norm_num : ∀ _ : ℝ, |(1 : ℝ)| ≤ 1) (h1ValueL (u t)) (waveTimeDeriv u t)
      have heq : (∫ x : ℝ, 1 * h1ValueL (u t) x * waveTimeDeriv u t x) =
          ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rwa [heq, one_mul] at h1
    have hut_sq_le : ‖waveTimeDeriv u t‖ ^ 2 ≤ 2 * dampedWaveEnergy V u t := by
      rw [dampedWaveEnergy_apply]
      have hpot_nn : 0 ≤ ∫ x : ℝ, V x * (h1ValueL (u t) x) ^ 2 :=
        integral_nonneg fun x ↦ mul_nonneg (hV.nonneg x) (sq_nonneg _)
      nlinarith [sq_nonneg ‖h1DerivL (u t)‖]
    have hcross_young :
        -(2 * thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x) ≤
          (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t +
            (4 * ε₂ ^ 2 / ε₁) * J₀ := by
      have hg_nn : 0 ≤ 2 * thetaG ε₂ θ (t : ℝ) := by
        rw [thetaG_apply]
        exact mul_nonneg two_pos.le (mul_nonneg hε₂.le (Real.rpow_nonneg ht1_pos.le _))
      have habs_le : -(2 * thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x) ≤
          2 * thetaG ε₂ θ (t : ℝ) * (‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖) := by
        have h1 := neg_le_abs
          (2 * thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x)
        rw [abs_mul, abs_of_nonneg hg_nn] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hcs_cross hg_nn)
      have hsq_young :
          2 * (ε₂ * (1 + (t : ℝ)) ^ (θ - 1)) * (‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖) ≤
            (1 / 4 : ℝ) * (ε₁ * (1 + (t : ℝ)) ^ θ) * ‖waveTimeDeriv u t‖ ^ 2 +
              (4 * ε₂ ^ 2 / ε₁) * (1 + (t : ℝ)) ^ (θ - 2) * ‖h1ValueL (u t)‖ ^ 2 := by
        have hp_θ : 0 < (1 + (t : ℝ)) ^ θ := Real.rpow_pos_of_pos ht1_pos θ
        have hpow_rel : ((1 + (t : ℝ)) ^ (θ - 1)) ^ 2 =
            (1 + (t : ℝ)) ^ θ * (1 + (t : ℝ)) ^ (θ - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht1_pos.le, ← Real.rpow_add ht1_pos]
          congr 1; push_cast; ring
        have hsq0 : 0 ≤
            (Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ) * ‖waveTimeDeriv u t‖ -
              (ε₂ * (1 + (t : ℝ)) ^ (θ - 1) /
                Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ)) * ‖h1ValueL (u t)‖) ^ 2 :=
          sq_nonneg _
        have hpos_s : 0 < (1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ := by positivity
        have hsq_s : Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ) ^ 2 =
            (1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ := Real.sq_sqrt hpos_s.le
        have hne_s : Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ) ≠ 0 :=
          (Real.sqrt_pos.mpr hpos_s).ne'
        have h2ab : 2 * (Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ) * ‖waveTimeDeriv u t‖) *
            ((ε₂ * (1 + (t : ℝ)) ^ (θ - 1) /
              Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ)) * ‖h1ValueL (u t)‖) =
            2 * (ε₂ * (1 + (t : ℝ)) ^ (θ - 1)) * (‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖) := by
          field_simp [hne_s]
        have hsq_b : ((ε₂ * (1 + (t : ℝ)) ^ (θ - 1) /
            Real.sqrt ((1 / 4 : ℝ) * ε₁ * (1 + (t : ℝ)) ^ θ)) * ‖h1ValueL (u t)‖) ^ 2 =
            (4 * ε₂ ^ 2 / ε₁) * (1 + (t : ℝ)) ^ (θ - 2) * ‖h1ValueL (u t)‖ ^ 2 := by
          rw [mul_pow, div_pow, hsq_s, mul_pow, hpow_rel]
          field_simp [hε₁.ne', hp_θ.ne']
        nlinarith [sq_nonneg ‖waveTimeDeriv u t‖]
      have hterm1 : (1 / 4 : ℝ) * (ε₁ * (1 + (t : ℝ)) ^ θ) * ‖waveTimeDeriv u t‖ ^ 2 ≤
          (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t := by
        rw [thetaF_apply]
        have h1 := mul_le_mul_of_nonneg_left hut_sq_le
          (show 0 ≤ (1 / 4 : ℝ) * (ε₁ * (1 + (t : ℝ)) ^ θ) by positivity)
        linarith only [h1]
      have hterm2 : (4 * ε₂ ^ 2 / ε₁) * (1 + (t : ℝ)) ^ (θ - 2) * ‖h1ValueL (u t)‖ ^ 2 ≤
          (4 * ε₂ ^ 2 / ε₁) * J₀ := by
        have h1 := mul_le_mul_of_nonneg_left hpow_m2_le1 (by positivity : 0 ≤ 4 * ε₂ ^ 2 / ε₁)
        rw [mul_one] at h1
        exact mul_le_mul h1 hu_norm_sq (sq_nonneg _) (by positivity)
      calc -(2 * thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, h1ValueL (u t) x * waveTimeDeriv u t x)
          ≤ 2 * thetaG ε₂ θ (t : ℝ) * (‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖) := habs_le
        _ = 2 * (ε₂ * (1 + (t : ℝ)) ^ (θ - 1)) * (‖h1ValueL (u t)‖ * ‖waveTimeDeriv u t‖) := by
            rw [thetaG_apply]
        _ ≤ (1 / 4 : ℝ) * (ε₁ * (1 + (t : ℝ)) ^ θ) * ‖waveTimeDeriv u t‖ ^ 2 +
              (4 * ε₂ ^ 2 / ε₁) * (1 + (t : ℝ)) ^ (θ - 2) * ‖h1ValueL (u t)‖ ^ 2 := hsq_young
        _ ≤ (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t +
              (4 * ε₂ ^ 2 / ε₁) * J₀ := add_le_add hterm1 hterm2
    have hderiv_g_le : deriv (thetaG ε₂ θ) (t : ℝ) * ∫ x : ℝ, (h1ValueL (u t) x) ^ 2 ≤
        ε₂ * |θ - 1| * J₀ := by
      have hint_u_norm : ∫ x : ℝ, (h1ValueL (u t) x) ^ 2 = ‖h1ValueL (u t)‖ ^ 2 := by
        simpa only [RCLike.inner_apply, conj_trivial, sq] using
          (L2.inner_def (𝕜 := ℝ) (h1ValueL (u t)) (h1ValueL (u t))).symm.trans
            (real_inner_self_eq_norm_sq (h1ValueL (u t)))
      rw [deriv_thetaG ε₂ θ t.coe_nonneg, hint_u_norm]
      have hc : ε₂ * (θ - 1) * (1 + (t : ℝ)) ^ (θ - 2) ≤ ε₂ * |θ - 1| := by
        calc ε₂ * (θ - 1) * (1 + (t : ℝ)) ^ (θ - 2)
            ≤ ε₂ * |θ - 1| * (1 + (t : ℝ)) ^ (θ - 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hε₂.le)
                (Real.rpow_nonneg ht1_pos.le _)
          _ ≤ ε₂ * |θ - 1| * 1 := mul_le_mul_of_nonneg_left hpow_m2_le1 (by positivity)
          _ = ε₂ * |θ - 1| := mul_one _
      exact mul_le_mul hc hu_norm_sq (sq_nonneg _) (by positivity)
    have hdamp_t_nn : 0 ≤ thetaG ε₂ θ (t : ℝ) * ∫ x : ℝ, a x * (h1ValueL (u t) x) ^ 2 := by
      rw [thetaG_apply]
      exact mul_nonneg (mul_nonneg hε₂.le (Real.rpow_nonneg ht1_pos.le _))
        (integral_nonneg fun x ↦ mul_nonneg (ha.nonneg x) (sq_nonneg _))
    have hG₀_ge : multiplierG V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) u t₀NN ≤ G₀ :=
      le_max_right _ _
    have hC₃_le : C₃ * (∫ s in (t₀NN : ℝ)..(t : ℝ),
        ∫ x : ℝ, a x * (h1ValueL (u s.toNNReal) x) ^ 2) ≤ C₃ * J₀ :=
      mul_le_mul_of_nonneg_left hdamp_tail_le hC₃.le
    have hhalf_energy : (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t ≤ K₀ := by
      have h_comm : (∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) =
          ∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * h1DerivL (u t) x * waveTimeDeriv u t x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [h_comm] at hG_bd
      dsimp only [K₀]
      linarith only [hhalf, hG_bd, hcross_young, hderiv_g_le, hdamp_t_nn, hG₀_ge, hC₃_le]
    have hp_θ : 0 < (1 + (t : ℝ)) ^ θ := Real.rpow_pos_of_pos ht1_pos θ
    have hE_final : dampedWaveEnergy V u t ≤ (2 * K₀ / ε₁) * ((1 + (t : ℝ)) ^ θ)⁻¹ := by
      rw [thetaF_apply] at hhalf_energy
      rw [le_mul_inv_iff₀ hp_θ, le_div_iff₀ hε₁]
      linarith only [hhalf_energy]
    have hC_ge2 : 2 * K₀ / ε₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    rw [Real.rpow_neg ht1_pos.le]
    exact hE_final.trans (mul_le_mul_of_nonneg_right hC_ge2 (inv_nonneg.mpr hp_θ.le))

/-! ### 3. Main Theorem 1.1 and Main Theorem 1.2 -/

private lemma existsUnique_dampedWave_of_decay {V a : ℝ → ℝ} {α a₁ R θ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (hV : IsMonotonePotential V)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁)
    (hdecay : ∃ C > 0, ∀ t : ℝ≥0,
      dampedWaveEnergy V (dampedWaveSol V a hV ha u₀ u₁) t ≤ C * (1 + (t : ℝ)) ^ θ) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a u₀ u₁ u ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, max R 0 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ θ := by
  let u := dampedWaveSol V a hV ha u₀ u₁
  have hu : IsWeakDampedWaveSol V a u₀ u₁ u := isWeakDampedWaveSol_dampedWaveSol V a hV ha u₀ u₁
  have hsupp₀ : HasInitialSupportInBall (max R 0) u₀ u₁ := hasInitialSupportInBall_max_zero hsupp
  obtain ⟨C, hC, hdec⟩ := hdecay
  refine ⟨u, ⟨hu, fun t x hx ↦ hu.eq_zero_of_lt_abs hV ha hsupp₀ t hx, C, hC, hdec⟩, ?_⟩
  rintro v ⟨hv, _, _⟩
  exact hv.eq_dampedWaveSol hV ha

/-- **Theorem 1.1**: Assume `(A.1)` with `0 ≤ α < 1` and `(A.2)`. If the initial
data `(u₀, u₁) ∈ H¹(ℝ) × L²(ℝ)` has compact support in `[-R, R]` (`(1.2)`), there exists a unique
weak solution `u ∈ C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` to `(1.1)` satisfying `u(t, x) = 0` for
`|x| > max R 0 + t` (`t ≥ 0`) and fast total energy decay `E(t) ≤ C (1 + t)⁻²` (`E(t) = O(t⁻²)`). -/
theorem theorem_1_1 {V a : ℝ → ℝ} {α a₁ R : ℝ}
    (ha : IsEffectiveDamping a α a₁) (hα : α < 1) (hV : IsMonotonePotential V)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a u₀ u₁ u ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, max R 0 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-2 : ℝ) := by
  refine existsUnique_dampedWave_of_decay ha hV hsupp ?_
  have hR₀ : 0 ≤ max R 0 := le_max_right R 0
  obtain ⟨ε₁, hε₁, ε₂, hε₂, ε₃, hε₃, k, hk, C₃, hC₃, t₀, ht₀, hparams⟩ :=
    exists_sec2_params_subcritical (R := max R 0 + 1) ha hα hV (by positivity)
  let t₁ : ℝ := max t₀ (2 * ε₃ / ε₁)
  have ht₁_ge1 : 1 ≤ t₁ := ht₀.trans (le_max_left _ _)
  have ht₁_half : 2 * ε₃ ≤ ε₁ * (1 + t₁) := by
    have h2 : 2 * ε₃ ≤ ε₁ * t₁ := (div_le_iff₀' hε₁).mp (le_max_right _ _)
    nlinarith
  exact energy_decay_of_theta_params hV ha (isWeakDampedWaveSol_dampedWaveSol V a hV ha u₀ u₁)
    hsupp hε₁ hε₂ hε₃ hk hC₃ two_pos le_rfl ht₁_ge1 ht₁_half fun t ht ↦ by
      have hp := hparams (t : ℝ) ((le_max_left _ _).trans ht)
      exact ⟨fun x hx ↦ hp.1 x (by linarith), hp.2.2.1, fun x _ ↦ hp.2.2.2 x⟩

/-- **Theorem 1.2, part `(1)`** (`\label{c21-1}`, `(1)`): Assume `(A.1)` with `α = 1` and
`0 < a₁ ≤ 2`, and `(A.2)`. If `(u₀, u₁) ∈ H¹(ℝ) × L²(ℝ)` satisfies `(1.2)`, then for every
`δ > 0`, the unique weak solution `u` to `(1.1)` vanishes for `|x| > max R 0 + t` and satisfies
`E(t) ≤ C (1 + t)^{-a₁ + δ}` (`E(t) = O(t^{-a₁ + δ})`). -/
theorem theorem_1_2_part1 {V a : ℝ → ℝ} {a₁ R : ℝ}
    (ha : IsEffectiveDamping a 1 a₁) (ha₁_le : a₁ ≤ 2) (hV : IsMonotonePotential V)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a u₀ u₁ u ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, max R 0 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-a₁ + δ) := by
  refine existsUnique_dampedWave_of_decay ha hV hsupp ?_
  let u := dampedWaveSol V a hV ha u₀ u₁
  have hu : IsWeakDampedWaveSol V a u₀ u₁ u := isWeakDampedWaveSol_dampedWaveSol V a hV ha u₀ u₁
  rcases le_or_gt a₁ δ with hbig | hsmall
  · refine ⟨max 1 (dampedWaveEnergy V u 0), by positivity, fun t ↦ ?_⟩
    have h1 : dampedWaveEnergy V u t ≤ max 1 (dampedWaveEnergy V u 0) :=
      (hu.dampedWaveEnergy_le_zero hV ha t).trans (le_max_right _ _)
    have h2 : 1 ≤ (1 + (t : ℝ)) ^ (-a₁ + δ) :=
      Real.one_le_rpow (by linarith [t.coe_nonneg]) (by linarith)
    nlinarith [show 0 < max 1 (dampedWaveEnergy V u 0) by positivity]
  · have hR₀ : 0 ≤ max R 0 := le_max_right R 0
    let θ : ℝ := a₁ - δ
    have hθ_pos : 0 < θ := sub_pos.mpr hsmall
    have hθ_lt : θ < a₁ := sub_lt_self a₁ hδ
    obtain ⟨ε₁, hε₁, ε₂, hε₂, ε₃, hε₃, k, hk, C₃, hC₃, t₀, ht₀, hparams⟩ :=
      exists_sec3_params_critical_le_two (R := max R 0 + 1) ha ha₁_le
        hθ_pos hθ_lt hV (by positivity)
    let t₁ : ℝ := max t₀ (2 * ε₃ / ε₁)
    have ht₁_ge1 : 1 ≤ t₁ := ht₀.trans (le_max_left _ _)
    have ht₁_half : 2 * ε₃ ≤ ε₁ * (1 + t₁) := by
      have h2 : 2 * ε₃ ≤ ε₁ * t₁ := (div_le_iff₀' hε₁).mp (le_max_right _ _)
      nlinarith
    obtain ⟨C, hC, hdec⟩ := energy_decay_of_theta_params hV ha hu hsupp hε₁ hε₂ hε₃ hk hC₃
      hθ_pos (hθ_lt.le.trans ha₁_le) ht₁_ge1 ht₁_half fun t ht ↦ by
        have hp := hparams (t : ℝ) ((le_max_left _ _).trans ht)
        exact ⟨fun x hx ↦ hp.1 x (by linarith), hp.2.1, fun x hx ↦ hp.2.2 x (by linarith)⟩
    refine ⟨C, hC, fun t ↦ ?_⟩
    have hrew : -θ = -a₁ + δ := by dsimp [θ]; ring
    simpa only [hrew] using hdec t

/-- **Theorem 1.2, part `(2)`** (`\label{c21-1}`, `(2)`): Assume `(A.1)` with `α = 1` and
`a₁ > 2`, and `(A.2)`. If `(u₀, u₁) ∈ H¹(ℝ) × L²(ℝ)` satisfies `(1.2)`, there exists a unique weak
solution `u` to `(1.1)` vanishing for `|x| > max R 0 + t` (`t ≥ 0`) and satisfying fast total
energy decay `E(t) ≤ C (1 + t)⁻²` (`E(t) = O(t⁻²)`). -/
theorem theorem_1_2_part2 {V a : ℝ → ℝ} {a₁ R : ℝ}
    (ha : IsEffectiveDamping a 1 a₁) (ha₁ : 2 < a₁) (hV : IsMonotonePotential V)
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (hsupp : HasInitialSupportInBall R u₀ u₁) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a u₀ u₁ u ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, max R 0 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-2 : ℝ) := by
  refine existsUnique_dampedWave_of_decay ha hV hsupp ?_
  have hR₀ : 0 ≤ max R 0 := le_max_right R 0
  obtain ⟨ε₁, hε₁, ε₂, hε₂, ε₃, hε₃, k, hk, C₃, hC₃, t₀, ht₀, hparams⟩ :=
    exists_sec2_params_critical_gt_two (R := max R 0 + 1) ha ha₁ hV (by positivity)
  let t₁ : ℝ := max t₀ (2 * ε₃ / ε₁)
  have ht₁_ge1 : 1 ≤ t₁ := ht₀.trans (le_max_left _ _)
  have ht₁_half : 2 * ε₃ ≤ ε₁ * (1 + t₁) := by
    have h2 : 2 * ε₃ ≤ ε₁ * t₁ := (div_le_iff₀' hε₁).mp (le_max_right _ _)
    nlinarith
  exact energy_decay_of_theta_params hV ha (isWeakDampedWaveSol_dampedWaveSol V a hV ha u₀ u₁)
    hsupp hε₁ hε₂ hε₃ hk hC₃ two_pos le_rfl ht₁_ge1 ht₁_half fun t ht ↦ by
      have hp := hparams (t : ℝ) ((le_max_left _ _).trans ht)
      exact ⟨fun x hx ↦ hp.1 x (by linarith), hp.2.1, fun x _ ↦ hp.2.2 x⟩

/-! ### 4. Non-degenerate Section 1 benchmark instantiations -/

/-- Indicator initial velocity `1_{[-1, 1]} ∈ L²(ℝ)` used in the Section 1 benchmark
instantiations. -/
noncomputable def benchmarkInitL2 : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) (by simp) (1 : ℝ)

private lemma hasInitialSupportInBall_benchmarkInitL2 :
    HasInitialSupportInBall 1 0 benchmarkInitL2 := by
  refine hasInitialSupportInBall_iff_ae.mpr ⟨Eventually.of_forall fun x _ ↦ by simp, ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
    (hs := measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℝ))]
    with x hx hgt
  dsimp only [benchmarkInitL2]
  rw [hx, Set.indicator_of_notMem]
  intro hmem
  linarith [(abs_le.mpr hmem)]

private lemma benchmark_of_main {V a : ℝ → ℝ} {α a₁ θ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (hV : IsMonotonePotential V)
    (hmain : ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a 0 benchmarkInitL2 u ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, max 1 0 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ θ) :
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a 0 benchmarkInitL2 u ∧
      u 0 = 0 ∧
      waveTimeDeriv u 0 = benchmarkInitL2 ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, 1 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ θ := by
  obtain ⟨u, ⟨hu, hcone, C, hC, hdecay⟩, huniq⟩ := hmain
  refine ⟨u, ⟨hu, hu.apply_zero, hu.waveTimeDeriv_zero, ?_, C, hC, hdecay⟩, ?_⟩
  · simpa only [max_eq_left zero_le_one] using hcone
  · rintro v ⟨hv, _, _, _, _⟩
    exact huniq v ⟨hv, fun _ _ hx ↦
      hv.eq_zero_of_lt_abs hV ha hasInitialSupportInBall_benchmarkInitL2 _
        (by simpa only [max_eq_left zero_le_one] using hx), C, hC, by
      simpa only [hv.eq_dampedWaveSol hV ha, hu.eq_dampedWaveSol hV ha] using hdecay⟩

/-- Non-degenerate benchmark instantiation of Theorem 1.1 on the Gaussian potential
`V(x) = V₀ exp(-x²)` (`V₀ > 0`) and subcritical damping `a(x) = a₁ (1 + |x|)^{-α}`
(`0 ≤ α < 1`, `a₁ > 0`) with nonzero initial velocity `u₁ = 1_{[-1, 1]}`. -/
theorem benchmark_gaussian_subcritical {V₀ α a₁ : ℝ}
    (hV₀ : 0 < V₀) (hα0 : 0 ≤ α) (hα1 : α < 1) (ha₁ : 0 < a₁) :
    let V : ℝ → ℝ := fun x ↦ V₀ * Real.exp (-(x ^ 2))
    let a : ℝ → ℝ := fun x ↦ a₁ / (1 + |x|) ^ α
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a 0 benchmarkInitL2 u ∧
      u 0 = 0 ∧
      waveTimeDeriv u 0 = benchmarkInitL2 ∧
      benchmarkInitL2 ≠ 0 ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, 1 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-2 : ℝ) := by
  intro V a
  have hV : IsMonotonePotential V := isMonotonePotential_gaussian hV₀
  have ha : IsEffectiveDamping a α a₁ := isEffectiveDamping_invOneAddAbsPow hα0 hα1.le ha₁
  have hu₁_ne : benchmarkInitL2 ≠ 0 := by
    intro hzero
    have hae0 : (benchmarkInitL2 : ℝ → ℝ) =ᵐ[volume] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
    have hae1 := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℝ))
    rw [Filter.EventuallyEq, ae_iff] at hae0 hae1
    have hnull := measure_union_null hae0 hae1
    have hpos : (0 : ℝ≥0∞) < volume (Set.Icc (-1 : ℝ) 1) := by simp
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆
        {x : ℝ | ¬(benchmarkInitL2 : ℝ → ℝ) x = 0} ∪
          {x : ℝ | ¬(benchmarkInitL2 : ℝ → ℝ) x =
            (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x} :=
      fun x hx ↦ by
        by_cases hx0 : (benchmarkInitL2 : ℝ → ℝ) x = 0
        · exact Or.inr (by simp [hx0, hx])
        · exact Or.inl hx0
    exact hpos.ne' (measure_mono_null hsub hnull)
  obtain ⟨u, ⟨hu, hu0, hut0, hcone, C, hC, hdecay⟩, huniq⟩ :=
    benchmark_of_main ha hV (theorem_1_1 ha hα1 hV hasInitialSupportInBall_benchmarkInitL2)
  exact ⟨u, ⟨hu, hu0, hut0, hu₁_ne, hcone, C, hC, hdecay⟩,
    fun v ⟨hv, hv0, hvt0, _, hcv, hdv⟩ ↦ huniq v ⟨hv, hv0, hvt0, hcv, hdv⟩⟩

/-- Non-degenerate benchmark instantiation of Theorem 1.2 part `(1)` on the algebraic potential
`V(x) = V₀ (1 + x²)^{-μ/2}` (`V₀ > 0`, `μ > 0`) and critical damping `a(x) = a₁ (1 + |x|)⁻¹`
(`0 < a₁ ≤ 2`) with nonzero initial velocity `u₁ = 1_{[-1, 1]}`. -/
theorem benchmark_algebraic_critical_le_two {V₀ μ a₁ δ : ℝ}
    (hV₀ : 0 < V₀) (hμ : 0 < μ) (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ 2) (hδ : 0 < δ) :
    let V : ℝ → ℝ := fun x ↦ V₀ * (1 + x ^ 2) ^ (-μ / 2)
    let a : ℝ → ℝ := fun x ↦ a₁ / (1 + |x|) ^ (1 : ℝ)
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a 0 benchmarkInitL2 u ∧
      u 0 = 0 ∧
      waveTimeDeriv u 0 = benchmarkInitL2 ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, 1 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-a₁ + δ) := by
  intro V a
  have hV : IsMonotonePotential V := isMonotonePotential_algebraic hV₀ hμ
  have ha : IsEffectiveDamping a 1 a₁ :=
    isEffectiveDamping_invOneAddAbsPow zero_le_one le_rfl ha₁_pos
  exact benchmark_of_main ha hV
    (theorem_1_2_part1 ha ha₁_le hV hasInitialSupportInBall_benchmarkInitL2 hδ)

/-- Non-degenerate benchmark instantiation of Theorem 1.2 part `(2)` on the Klein–Gordon potential
`V(x) = V₀` (`V₀ > 0`) and supercritical-coefficient critical damping `a(x) = a₁ (1 + |x|)⁻¹`
(`a₁ > 2`) with nonzero initial velocity `u₁ = 1_{[-1, 1]}`. -/
theorem benchmark_kleinGordon_critical_gt_two {V₀ a₁ : ℝ}
    (hV₀ : 0 < V₀) (ha₁ : 2 < a₁) :
    let V : ℝ → ℝ := fun _ ↦ V₀
    let a : ℝ → ℝ := fun x ↦ a₁ / (1 + |x|) ^ (1 : ℝ)
    ∃! u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2,
      IsWeakDampedWaveSol V a 0 benchmarkInitL2 u ∧
      u 0 = 0 ∧
      waveTimeDeriv u 0 = benchmarkInitL2 ∧
      (∀ t : ℝ≥0, ∀ x : ℝ, 1 + (t : ℝ) < |x| → h1ToBCFL (u t) x = 0) ∧
      ∃ C > 0, ∀ t : ℝ≥0, dampedWaveEnergy V u t ≤ C * (1 + (t : ℝ)) ^ (-2 : ℝ) := by
  intro V a
  have hV : IsMonotonePotential V := isMonotonePotential_const hV₀
  have ha : IsEffectiveDamping a 1 a₁ :=
    isEffectiveDamping_invOneAddAbsPow zero_le_one le_rfl (by linarith)
  exact benchmark_of_main ha hV
    (theorem_1_2_part2 ha ha₁ hV hasInitialSupportInBall_benchmarkInitL2)

end Papers.arxiv_2305_12666

end
