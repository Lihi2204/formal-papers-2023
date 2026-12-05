module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.PolylogQuadrature

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bose–Einstein Condensation Steady State, Parameter Repair, Conservation, and $H$-Theorem

Formalization of Section 2.2 of Li, Lu, and Wang (`arXiv:2312.16585v1`): critical Bose
Maxwellian integrability and moments ($D \ge 3$), the measure-valued BEC steady state
$\tilde{\mathcal{M}}_q$, repaired parameters $(T, m_0)$ with uniqueness and threshold
equivalence, the confirmed `\eqref{eq:BE_deg_T}` discrepancy and $D = 3$ counterexample,
collisional conservation, the measure-valued BGK $H$-theorem, and non-vacuity.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Critical Bose Maxwellian: `criticalBoseMaxwellian`, `criticalBoseMaxwellian_def`,
  `criticalBoseMaxwellian_apply`, `criticalBoseMaxwellian_eq_exp_sub_one`,
  `criticalBoseMaxwellian_nonneg`, `criticalBoseMaxwellian_pos`,
  `integrable_criticalBoseMaxwellian`, `integrable_norm_sub_sq_mul_criticalBoseMaxwellian`,
  `integrable_smul_criticalBoseMaxwellian`, `integrable_mul_norm_sq_criticalBoseMaxwellian`,
  `macroDensity_criticalBoseMaxwellian`, `macroDensity_criticalBoseMaxwellian_pos`,
  `integral_smul_criticalBoseMaxwellian`, `macroVelocity_criticalBoseMaxwellian`,
  `integral_norm_sub_sq_criticalBoseMaxwellian`.
* BEC measure: `boseCondensateMeasure`, `boseCondensateMeasure_def`,
  `integrable_boseCondensateMeasure_iff`, `integral_boseCondensateMeasure_smul`,
  `integral_boseCondensateMeasure`, `isFiniteMeasure_boseCondensateMeasure`,
  `boseCondensateMeasure_real_univ`, `integral_one_boseCondensateMeasure`,
  `integral_id_boseCondensateMeasure`, `integral_norm_sub_sq_boseCondensateMeasure`,
  `integral_norm_sub_sq_boseCondensateMeasure_eq`.
* Repaired parameters & erratum: `boseCondensateTemp`, `boseCondensateTemp_def`,
  `boseCondensateTemp_pos`, `boseCondensateMass`, `boseCondensateMass_def`,
  `boseCondensateMeasure_moments_iff`, `boseCondensate_existsUnique`,
  `boseCondensateMass_nonneg_iff`, `boseCondensateMass_pos_iff`, `paperBoseCondensateTemp`,
  `paperBoseCondensateTemp_def`, `paperBoseCondensateTemp_pos`,
  `integral_norm_sub_sq_paperBoseCondensateMeasure`,
  `integral_norm_sub_sq_paperBoseCondensateMeasure_lt`,
  `paperBoseCondensateTemp_counterexample_three`.
* Conservation, $H$-theorem & non-vacuity: `MatchesCondensateMoments`,
  `matchesCondensateMoments_def`, `matchesCondensateMoments_iff`,
  `integral_boseCondensate_mass_sub_eq_zero`, `integral_boseCondensate_coord_sub_eq_zero`,
  `integral_boseCondensate_norm_sq_sub_eq_zero`,
  `integral_boseCondensate_entropy_sub_nonpos`,
  `integral_boseCondensate_entropy_sub_eq_zero_iff`, `boseCondensate_hTheorem_nonvacuity`.

## Source correspondence

* `article_ansatz.tex`, Section 2.2: `\label{eq:condensation}`, `\label{eq:BE_deg_T}`.

## Formalization Notes

* `article_ansatz.tex:124` (`\eqref{eq:BE_deg_T}`) writes
  $T = \frac{2 \zeta(D/2)}{D \zeta((D+2)/2)} e_0$, omitting $m_0$. The resulting BEC measure has
  centered kinetic energy $2 (\rho - m_{0,\mathrm{pap}}) e_0 < 2 \rho e_0$ when
  $m_{0,\mathrm{pap}} > 0$ and $e_0 > 0$ (witnessed at $D = 3, \theta_0 = -1, e_0 = 1, \rho = 100$);
  the unique matching temperature is `boseCondensateTemp D ρ e₀ θ₀`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2312_16585

private lemma zeta_half_eq_polylog {n : ℕ} (hn : 3 ≤ n) :
    (riemannZeta ((n : ℝ) / 2)).re = Real.boseEinsteinIntegral ((n : ℝ) / 2) 1 := by
  have hn' : (1 : ℝ) < (n : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h := (Real.boseEinsteinIntegral_one_right_eq_re_riemannZeta hn').symm
  rwa [Complex.ofReal_div, Complex.ofReal_ofNat] at h

private lemma zeta_half_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (riemannZeta ((n : ℝ) / 2)).re := by
  have hn' : (1 : ℝ) < (n : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [zeta_half_eq_polylog hn]
  exact Real.boseEinsteinIntegral_one_right_pos hn'

private lemma fin_sum_integral {D : ℕ} (s : Finset (Fin D))
    {g : Fin D → EuclideanSpace ℝ (Fin D) → ℝ} (hg : ∀ k ∈ s, Integrable (g k) volume) :
    Integrable (fun v ↦ ∑ k ∈ s, g k v) volume ∧
      (∫ v, ∑ k ∈ s, g k v) = ∑ k ∈ s, ∫ v, g k v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    have hk := hg k (mem_insert_self k s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (mem_insert_of_mem hi)
    simp_rw [sum_insert hks]
    exact ⟨hk.add hs_int, by rw [integral_add hk hs_int, hs_eq]⟩

/-! ### Section 1: Critical Bose Maxwellian ($z \theta_0 = -1$) -/

section CriticalBoseMaxwellian

variable {D : ℕ}

/-- Critical Bose–Einstein local equilibrium at $z \theta_0 = -1$ ($z = -\theta_0^{-1}$). -/
noncomputable def criticalBoseMaxwellian (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  quantumMaxwellian (-θ₀⁻¹) u T θ₀ v

/-- Unfolding identity for `criticalBoseMaxwellian`. -/
theorem criticalBoseMaxwellian_def (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) :
    criticalBoseMaxwellian u T θ₀ = quantumMaxwellian (-θ₀⁻¹) u T θ₀ := by rfl

@[simp, grind =]
lemma criticalBoseMaxwellian_apply (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    criticalBoseMaxwellian u T θ₀ v = quantumMaxwellian (-θ₀⁻¹) u T θ₀ v := by rfl

/-- Exponential-denominator form $\lvert \theta_0 \rvert^{-1} (\exp(\lVert v - u \rVert^2 / (2 T))
- 1)^{-1}$ of `criticalBoseMaxwellian` for $\theta_0 < 0$. -/
theorem criticalBoseMaxwellian_eq_exp_sub_one {θ₀ : ℝ} (hθ : θ₀ < 0)
    (u : EuclideanSpace ℝ (Fin D)) (T : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    criticalBoseMaxwellian u T θ₀ v =
      |θ₀|⁻¹ * (Real.exp (‖v - u‖ ^ 2 / (2 * T)) - 1)⁻¹ := by
  rw [criticalBoseMaxwellian_apply, quantumMaxwellian_def, inv_neg, inv_inv, abs_of_neg hθ]
  have hfac : -(θ₀ * Real.exp (‖v - u‖ ^ 2 / (2 * T))) + θ₀ =
      (-θ₀) * (Real.exp (‖v - u‖ ^ 2 / (2 * T)) - 1) := by ring
  rw [neg_mul, hfac, mul_inv, mul_comm]

/-- Pointwise non-negativity of `criticalBoseMaxwellian` for $T > 0$ and $\theta_0 < 0$. -/
theorem criticalBoseMaxwellian_nonneg {T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0)
    (u v : EuclideanSpace ℝ (Fin D)) : 0 ≤ criticalBoseMaxwellian u T θ₀ v := by
  rw [criticalBoseMaxwellian_eq_exp_sub_one hθ]
  have hexp : 1 ≤ Real.exp (‖v - u‖ ^ 2 / (2 * T)) :=
    Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity))
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (sub_nonneg.mpr hexp))

/-- Strict positivity of `criticalBoseMaxwellian` off $v = u$ for $T > 0$ and $\theta_0 < 0$. -/
theorem criticalBoseMaxwellian_pos {T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0)
    (u : EuclideanSpace ℝ (Fin D)) {v : EuclideanSpace ℝ (Fin D)} (hvu : v ≠ u) :
    0 < criticalBoseMaxwellian u T θ₀ v := by
  rw [criticalBoseMaxwellian_apply]
  exact quantumMaxwellian_pos_of_bose_critical (neg_pos.mpr (inv_lt_zero.mpr hθ)) hT
    (by rw [neg_mul, inv_mul_cancel₀ hθ.ne]) u hvu

private lemma measurable_criticalBoseMaxwellian (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) :
    Measurable (criticalBoseMaxwellian u T θ₀) := by
  rw [criticalBoseMaxwellian_def, funext (quantumMaxwellian_def (-θ₀⁻¹) u T θ₀)]
  fun_prop

/-- Bochner integrability of `criticalBoseMaxwellian u T θ₀` for $D \ge 3$, $T > 0$,
and $\theta_0 < 0$. -/
theorem integrable_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0)
    (u : EuclideanSpace ℝ (Fin D)) : Integrable (criticalBoseMaxwellian u T θ₀) volume := by
  have h0 : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
      quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w) volume := by
    simpa [velocityMonomial_zero] using
      integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical (D := D)
        (neg_pos.mpr (inv_lt_zero.mpr hθ)) hT (by rw [neg_mul, inv_mul_cancel₀ hθ.ne])
        (α := 0) (by simp; omega)
  refine (h0.comp_sub_right u).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [criticalBoseMaxwellian_apply, quantumMaxwellian_def, quantumMaxwellian_def, sub_zero]

/-- Bochner integrability of $v \mapsto \lVert v - u \rVert^2 \mathcal{M}_{\mathrm{crit}}(v)$
for $D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem integrable_norm_sub_sq_mul_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ}
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * criticalBoseMaxwellian u T θ₀ v) volume := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  have hk : ∀ k : Fin D, Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
      quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * (w k) ^ 2) volume := fun k ↦ by
    have hsum : (∑ d : Fin D, Pi.single k 2 d) = 2 := by
      rw [sum_eq_single k (fun d _ hdk ↦ Pi.single_eq_of_ne hdk _)
        (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
    simpa [velocityMonomial_single] using
      integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical hz hT hcrit
        (α := Pi.single k 2) (by rw [hsum]; omega)
  have hsum : Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
      ‖w‖ ^ 2 * quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w) volume := by
    have heq : (fun w : EuclideanSpace ℝ (Fin D) ↦
          ‖w‖ ^ 2 * quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w) =
        fun w ↦ ∑ k : Fin D, quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * (w k) ^ 2 := by
      ext w; rw [← mul_sum, EuclideanSpace.norm_sq_eq, mul_comm]
      congr 1; exact sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]
    rw [heq]; exact (fin_sum_integral Finset.univ fun k _ ↦ hk k).1
  refine (hsum.comp_sub_right u).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [criticalBoseMaxwellian_apply, quantumMaxwellian_def, quantumMaxwellian_def, sub_zero]

/-- Bochner integrability of $v \mapsto \mathcal{M}_{\mathrm{crit}}(v) \cdot v$ for $D \ge 3$,
$T > 0$, and $\theta_0 < 0$. -/
theorem integrable_smul_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v • v) volume := by
  have hdom := ((integrable_criticalBoseMaxwellian hD hT hθ u).const_mul (1 + ‖u‖)).add
    (integrable_norm_sub_sq_mul_criticalBoseMaxwellian hD hT hθ u)
  refine hdom.mono' (((measurable_criticalBoseMaxwellian u T θ₀).smul
    measurable_id).aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
  have hnn := criticalBoseMaxwellian_nonneg hT hθ u v
  dsimp only [Pi.add_apply]; rw [norm_smul, Real.norm_of_nonneg hnn]
  have h1 : ‖v - u‖ ≤ 1 + ‖v - u‖ ^ 2 := by
    rcases le_or_gt ‖v - u‖ 1 with hle | hgt <;> nlinarith [norm_nonneg (v - u)]
  nlinarith [norm_le_norm_sub_add v u]

/-- Bochner integrability of $v \mapsto \mathcal{M}_{\mathrm{crit}}(v) \lVert v \rVert^2$ for
$D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem integrable_mul_norm_sq_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v * ‖v‖ ^ 2) volume := by
  have hdom := ((integrable_norm_sub_sq_mul_criticalBoseMaxwellian hD hT hθ u).const_mul 2).add
    ((integrable_criticalBoseMaxwellian hD hT hθ u).const_mul (2 * ‖u‖ ^ 2))
  refine hdom.mono' (((measurable_criticalBoseMaxwellian u T θ₀).mul
    (continuous_norm.measurable.pow_const 2)).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hnn := criticalBoseMaxwellian_nonneg hT hθ u v
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
  have hsq : ‖v‖ ^ 2 ≤ (‖v - u‖ + ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add v u) 2
  nlinarith [sq_nonneg (‖v - u‖ - ‖u‖)]

/-- Exact critical Bose mass $(2 \pi T)^{D / 2} \lvert \theta_0 \rvert^{-1} \zeta(D / 2)$ for
$D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem macroDensity_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    macroDensity (criticalBoseMaxwellian u T θ₀) =
      (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  rw [criticalBoseMaxwellian_def,
    macroDensity_quantumMaxwellian_eq_polylog u hz hT hθ.ne (Or.inr ⟨hcrit, hD⟩),
    show -(-θ₀⁻¹) * θ₀ = 1 by rw [neg_neg, inv_mul_cancel₀ hθ.ne],
    ← zeta_half_eq_polylog hD, abs_of_neg hθ, Real.mul_rpow (by positivity) hT.le]
  set Z := (riemannZeta ((D : ℝ) / 2)).re; ring

/-- Strict positivity of `macroDensity (criticalBoseMaxwellian u T θ₀)` for $D \ge 3$, $T > 0$,
and $\theta_0 < 0$. -/
theorem macroDensity_criticalBoseMaxwellian_pos (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    0 < macroDensity (criticalBoseMaxwellian u T θ₀) := by
  rw [macroDensity_criticalBoseMaxwellian hD hT hθ u]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (abs_pos.mpr hθ.ne))
    (zeta_half_pos hD)

/-- Momentum integral $\int_{\mathbb{R}^D} \mathcal{M}_{\mathrm{crit}}(v) v \, \mathrm{d}v =
\rho(\mathcal{M}_{\mathrm{crit}}) u$ for $D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem integral_smul_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, criticalBoseMaxwellian u T θ₀ v • v) =
      macroDensity (criticalBoseMaxwellian u T θ₀) • u := by
  have hM := integrable_criticalBoseMaxwellian hD hT hθ u
  have hMv := integrable_smul_criticalBoseMaxwellian hD hT hθ u
  let G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun v ↦ criticalBoseMaxwellian u T θ₀ v • (v - u)
  have hG_odd : ∀ v, G ((2 : ℝ) • u - v) = -G v := fun v ↦ by
    have hsub : (2 : ℝ) • u - v - u = -(v - u) := by ext i; simp; ring
    have hM_refl : criticalBoseMaxwellian u T θ₀ ((2 : ℝ) • u - v) =
        criticalBoseMaxwellian u T θ₀ v := by
      simp only [criticalBoseMaxwellian_apply, quantumMaxwellian_def, hsub, norm_neg]
    dsimp [G]; rw [hM_refl, hsub, smul_neg]
  have hG_zero : (∫ v, G v) = 0 := by
    have hrefl : (∫ v, G v) = -(∫ v, G v) := by
      calc (∫ v, G v) = ∫ v, G ((2 : ℝ) • u - v) :=
            (integral_sub_left_eq_self G volume ((2 : ℝ) • u)).symm
        _ = ∫ v, -G v := by simp_rw [hG_odd]
        _ = -(∫ v, G v) := integral_neg G
    have h2 : (2 : ℝ) • (∫ v, G v) = 0 := by
      rw [two_smul]; nth_rw 2 [hrefl]; rw [add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hG_int : Integrable G volume := by
    rw [show G = fun v ↦ criticalBoseMaxwellian u T θ₀ v • v -
        criticalBoseMaxwellian u T θ₀ v • u by ext v i; simp [G, smul_sub]]
    exact hMv.sub (hM.smul_const u)
  rw [show (fun v ↦ criticalBoseMaxwellian u T θ₀ v • v) =
      fun v ↦ G v + criticalBoseMaxwellian u T θ₀ v • u by ext v i; simp [G, smul_sub],
    integral_add hG_int (hM.smul_const u), hG_zero, zero_add,
    integral_smul_const, macroDensity_def]

/-- Bulk velocity recovery $\mathrm{macroVelocity}(\mathcal{M}_{\mathrm{crit}}) = u$ for
$D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem macroVelocity_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    macroVelocity (criticalBoseMaxwellian u T θ₀) = u := by
  rw [macroVelocity_def, integral_smul_criticalBoseMaxwellian hD hT hθ u, smul_smul,
    inv_mul_cancel₀ (macroDensity_criticalBoseMaxwellian_pos hD hT hθ u).ne', one_smul]

/-- Exact centered kinetic energy $\int_{\mathbb{R}^D} \lVert v - u \rVert^2
\mathcal{M}_{\mathrm{crit}}(v) \, \mathrm{d}v = D (2 \pi)^{D/2} T^{(D+2)/2}
\lvert \theta_0 \rvert^{-1} \zeta((D + 2) / 2)$ for $D \ge 3$, $T > 0$, and $\theta_0 < 0$. -/
theorem integral_norm_sub_sq_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, ‖v - u‖ ^ 2 * criticalBoseMaxwellian u T θ₀ v) =
      (D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ (((D + 2 : ℕ) : ℝ) / 2) / |θ₀| *
        (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  have hpoly := integral_norm_sub_sq_quantumMaxwellian_eq_polylog u hz hT hθ.ne
    (Or.inr ⟨hcrit, hD⟩)
  rw [show -(-θ₀⁻¹) * θ₀ = 1 by rw [neg_neg, inv_mul_cancel₀ hθ.ne], Nat.add_comm 2 D,
    ← zeta_half_eq_polylog (by omega : 3 ≤ D + 2)] at hpoly
  have hmul2 := congrArg (2 * ·) hpoly
  simp only [← mul_assoc] at hmul2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at hmul2
  rw [criticalBoseMaxwellian_def, hmul2, abs_of_neg hθ]
  set Z₂ := (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re
  field_simp [hθ.ne]

end CriticalBoseMaxwellian

/-! ### Section 2: Measure-Valued Bose–Einstein Condensation Steady State -/

section BoseCondensateMeasure

variable {D : ℕ}

/-- Measure-valued BEC steady state
$\tilde{\mathcal{M}}_q = m_0 \delta_u + \mathcal{M}_{\mathrm{crit}} \, \mathrm{d}v$. -/
noncomputable def boseCondensateMeasure (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin D)) :=
  ENNReal.ofReal m₀ • Measure.dirac u +
    volume.withDensity (fun v ↦ ENNReal.ofReal (criticalBoseMaxwellian u T θ₀ v))

/-- Unfolding identity for `boseCondensateMeasure`. -/
theorem boseCondensateMeasure_def (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) :
    boseCondensateMeasure m₀ u T θ₀ = ENNReal.ofReal m₀ • Measure.dirac u +
      volume.withDensity (fun v ↦ ENNReal.ofReal (criticalBoseMaxwellian u T θ₀ v)) := by rfl

private lemma measurable_ofReal_criticalBoseMaxwellian (u : EuclideanSpace ℝ (Fin D))
    (T θ₀ : ℝ) :
    Measurable (fun v ↦ ENNReal.ofReal (criticalBoseMaxwellian u T θ₀ v)) :=
  ENNReal.measurable_ofReal.comp (measurable_criticalBoseMaxwellian u T θ₀)

/-- Integrability criterion with respect to `boseCondensateMeasure`. -/
theorem integrable_boseCondensateMeasure_iff {m₀ T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0)
    (u : EuclideanSpace ℝ (Fin D)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin D) → E} :
    Integrable g (boseCondensateMeasure m₀ u T θ₀) ↔
      Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v • g v) volume := by
  rw [boseCondensateMeasure_def, integrable_add_measure]
  have hdir : Integrable g (ENNReal.ofReal m₀ • Measure.dirac u) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  rw [and_iff_right hdir, integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_criticalBoseMaxwellian u T θ₀)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun v ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (criticalBoseMaxwellian_nonneg hT hθ u v)])

/-- Bochner integral evaluation against `boseCondensateMeasure` for vector-valued integrands. -/
theorem integral_boseCondensateMeasure_smul {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀) (hT : 0 < T)
    (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : EuclideanSpace ℝ (Fin D) → E}
    (hg : Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v • g v) volume) :
    (∫ v, g v ∂boseCondensateMeasure m₀ u T θ₀) =
      m₀ • g u + ∫ v, criticalBoseMaxwellian u T θ₀ v • g v := by
  have hdir : Integrable g (ENNReal.ofReal m₀ • Measure.dirac u) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  have hwd : Integrable g
      (volume.withDensity (fun v ↦ ENNReal.ofReal (criticalBoseMaxwellian u T θ₀ v))) := by
    rw [integrable_withDensity_iff_integrable_smul'
      (measurable_ofReal_criticalBoseMaxwellian u T θ₀)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hg.congr (Eventually.of_forall fun v ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (criticalBoseMaxwellian_nonneg hT hθ u v)])
  rw [boseCondensateMeasure_def, integral_add_measure hdir hwd, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hm₀,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_criticalBoseMaxwellian u T θ₀)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (criticalBoseMaxwellian_nonneg hT hθ u v)])

/-- Bochner integral evaluation against `boseCondensateMeasure` for scalar integrands. -/
theorem integral_boseCondensateMeasure {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀) (hT : 0 < T) (hθ : θ₀ < 0)
    (u : EuclideanSpace ℝ (Fin D)) {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Integrable (fun v ↦ g v * criticalBoseMaxwellian u T θ₀ v) volume) :
    (∫ v, g v ∂boseCondensateMeasure m₀ u T θ₀) =
      m₀ * g u + ∫ v, g v * criticalBoseMaxwellian u T θ₀ v := by
  have hg' : Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v • g v) volume := by
    simpa [smul_eq_mul, mul_comm] using hg
  simpa [smul_eq_mul, mul_comm] using integral_boseCondensateMeasure_smul hm₀ hT hθ u hg'

/-- Finiteness of `boseCondensateMeasure` on $\mathbb{R}^D$ for $D \ge 3$, $T > 0$,
and $\theta_0 < 0$. -/
theorem isFiniteMeasure_boseCondensateMeasure (hD : 3 ≤ D) (m₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin D)) {T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0) :
    IsFiniteMeasure (boseCondensateMeasure m₀ u T θ₀) := by
  rw [← integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0),
    integrable_boseCondensateMeasure_iff hT hθ u]
  simpa only [smul_eq_mul, mul_one] using integrable_criticalBoseMaxwellian hD hT hθ u

/-- Total mass of `boseCondensateMeasure` via `Measure.real` equals $m_0 + M_{\mathrm{crit}}$. -/
theorem boseCondensateMeasure_real_univ (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (boseCondensateMeasure m₀ u T θ₀).real Set.univ =
      m₀ + (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re := by
  have hint : Integrable (fun v ↦ (1 : ℝ) * criticalBoseMaxwellian u T θ₀ v) volume := by
    simpa only [one_mul] using integrable_criticalBoseMaxwellian hD hT hθ u
  have h1 := integral_boseCondensateMeasure hm₀ hT hθ u hint
  rw [integral_const, smul_eq_mul, mul_one] at h1
  simp only [one_mul, mul_one] at h1
  rwa [← macroDensity_def, macroDensity_criticalBoseMaxwellian hD hT hθ u] at h1

/-- Constant-one integral $\int_{\mathbb{R}^D} 1 \, \mathrm{d}\tilde{\mathcal{M}}_q = m_0 +
(2 \pi T)^{D / 2} \lvert \theta_0 \rvert^{-1} \zeta(D / 2)$. -/
theorem integral_one_boseCondensateMeasure (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀) =
      m₀ + (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re := by
  rw [integral_const, smul_eq_mul, mul_one]
  exact boseCondensateMeasure_real_univ hD hm₀ hT hθ u

/-- Momentum integral $\int_{\mathbb{R}^D} v \, \mathrm{d}\tilde{\mathcal{M}}_q =
(m_0 + M_{\mathrm{crit}}) u$. -/
theorem integral_id_boseCondensateMeasure (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) =
      (m₀ + (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re) • u := by
  rw [integral_boseCondensateMeasure_smul hm₀ hT hθ u
      (integrable_smul_criticalBoseMaxwellian hD hT hθ u),
    integral_smul_criticalBoseMaxwellian hD hT hθ u,
    macroDensity_criticalBoseMaxwellian hD hT hθ u, add_smul]

/-- Centered kinetic-energy integral against `boseCondensateMeasure` (zero Dirac term). -/
theorem integral_norm_sub_sq_boseCondensateMeasure (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) =
      ∫ v, ‖v - u‖ ^ 2 * criticalBoseMaxwellian u T θ₀ v := by
  rw [integral_boseCondensateMeasure hm₀ hT hθ u
    (integrable_norm_sub_sq_mul_criticalBoseMaxwellian hD hT hθ u)]
  simp

/-- Closed-form centered kinetic energy of `boseCondensateMeasure`. -/
theorem integral_norm_sub_sq_boseCondensateMeasure_eq (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D)) :
    (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) =
      (D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ (((D + 2 : ℕ) : ℝ) / 2) / |θ₀| *
        (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re := by
  rw [integral_norm_sub_sq_boseCondensateMeasure hD hm₀ hT hθ u,
    integral_norm_sub_sq_criticalBoseMaxwellian hD hT hθ u]

end BoseCondensateMeasure

/-! ### Section 3: Repaired Condensate Parameters and BEC Threshold -/

section RepairedParameters

/-- Repaired BEC equilibrium temperature:
$T = \big(2 \lvert \theta_0 \rvert \rho e_0 / (D (2 \pi)^{D/2} \zeta((D+2)/2))\big)^{2/(D+2)}$. -/
noncomputable def boseCondensateTemp (D : ℕ) (ρ e₀ θ₀ : ℝ) : ℝ :=
  (2 * |θ₀| * ρ * e₀ /
      ((D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
        (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re)) ^
    ((2 : ℝ) / (D + 2))

/-- Unfolding identity for `boseCondensateTemp`. -/
theorem boseCondensateTemp_def (D : ℕ) (ρ e₀ θ₀ : ℝ) :
    boseCondensateTemp D ρ e₀ θ₀ =
      (2 * |θ₀| * ρ * e₀ /
          ((D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
            (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re)) ^
        ((2 : ℝ) / (D + 2)) := by rfl

/-- Strict positivity of `boseCondensateTemp` for $D \ge 1$, $\rho > 0$, $e_0 > 0$,
and $\theta_0 \ne 0$. -/
theorem boseCondensateTemp_pos {D : ℕ} (hD : 1 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ ≠ 0) : 0 < boseCondensateTemp D ρ e₀ θ₀ := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hzeta_pos := zeta_half_pos (n := D + 2) (by omega)
  rw [boseCondensateTemp_def]
  exact Real.rpow_pos_of_pos (div_pos (by positivity [abs_pos.mpr hθ]) (by positivity)) _

/-- Condensate Dirac mass
$m_0 = \rho - (2 \pi T)^{D / 2} \lvert \theta_0 \rvert^{-1} \zeta(D / 2)$. -/
noncomputable def boseCondensateMass (D : ℕ) (ρ T θ₀ : ℝ) : ℝ :=
  ρ - (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re

/-- Unfolding identity for `boseCondensateMass`. -/
theorem boseCondensateMass_def (D : ℕ) (ρ T θ₀ : ℝ) :
    boseCondensateMass D ρ T θ₀ =
      ρ - (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re := by rfl

private lemma boseCondensateTemp_rpow_eq {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) :
    (D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
        (boseCondensateTemp D ρ e₀ θ₀) ^ (((D + 2 : ℕ) : ℝ) / 2) / |θ₀| *
          (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re = 2 * ρ * e₀ := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hzeta2_pos := zeta_half_pos (n := D + 2) (by omega)
  set Z₂ := (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re
  set C : ℝ := (D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) * Z₂
  have hC_pos : 0 < C := by positivity
  have hexp : ((2 : ℝ) / ((D : ℝ) + 2)) * (((D + 2 : ℕ) : ℝ) / 2) = 1 := by
    push_cast; field_simp [show (D : ℝ) + 2 ≠ 0 by positivity]
  have hrpow : (boseCondensateTemp D ρ e₀ θ₀) ^ (((D + 2 : ℕ) : ℝ) / 2) =
      2 * |θ₀| * ρ * e₀ / C := by
    rw [boseCondensateTemp_def, ← Real.rpow_mul (by positivity), hexp, Real.rpow_one]
  rw [hrpow]; dsimp [C]; field_simp [abs_ne_zero.mpr hθ.ne, hD_pos.ne', hzeta2_pos.ne']

/-- Uniqueness characterization of the repaired BEC parameters `(T, m₀)` matching mass `ρ` and
centered kinetic energy `2 * ρ * e₀` among all `T > 0`, `m₀ ≥ 0`. -/
theorem boseCondensateMeasure_moments_iff {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ T m₀ : ℝ}
    (hρ : 0 < ρ) (he₀ : 0 < e₀) (hθ : θ₀ < 0) (hT : 0 < T) (hm₀ : 0 ≤ m₀)
    (u : EuclideanSpace ℝ (Fin D)) :
    ((∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀) = ρ ∧
        (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) = 2 * ρ * e₀) ↔
      T = boseCondensateTemp D ρ e₀ θ₀ ∧
        m₀ = boseCondensateMass D ρ (boseCondensateTemp D ρ e₀ θ₀) θ₀ := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hzeta2_pos := zeta_half_pos (n := D + 2) (by omega)
  have hT_rep_pos := boseCondensateTemp_pos (by omega : 1 ≤ D) hρ he₀ hθ.ne
  rw [integral_one_boseCondensateMeasure hD hm₀ hT hθ u,
    integral_norm_sub_sq_boseCondensateMeasure_eq hD hm₀ hT hθ u]
  constructor
  · rintro ⟨hmass, henergy⟩
    set c : ℝ := (D : ℝ) * (2 * Real.pi) ^ ((D : ℝ) / 2) / |θ₀| *
      (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re
    have hc_pos : 0 < c := by positivity [abs_pos.mpr hθ.ne]
    have hpow_eq : T ^ (((D + 2 : ℕ) : ℝ) / 2) =
        (boseCondensateTemp D ρ e₀ θ₀) ^ (((D + 2 : ℕ) : ℝ) / 2) :=
      mul_left_cancel₀ hc_pos.ne'
        (by linear_combination henergy - boseCondensateTemp_rpow_eq hD hρ he₀ hθ)
    have hq_pos : (0 : ℝ) < ((D + 2 : ℕ) : ℝ) / 2 := by push_cast; positivity
    have hT_eq : T = boseCondensateTemp D ρ e₀ θ₀ :=
      Real.rpow_left_injOn hq_pos.ne' hT.le hT_rep_pos.le hpow_eq
    subst hT_eq; refine ⟨rfl, ?_⟩; rw [boseCondensateMass_def]; linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, boseCondensateTemp_rpow_eq hD hρ he₀ hθ⟩
    rw [boseCondensateMass_def]; ring

/-- Unique existence of `(T, m₀)` with `0 < T`, `0 ≤ m₀` matching mass `ρ` and centered kinetic
energy `2 * ρ * e₀` when the condensate mass is non-negative. -/
theorem boseCondensate_existsUnique {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D))
    (hm : 0 ≤ boseCondensateMass D ρ (boseCondensateTemp D ρ e₀ θ₀) θ₀) :
    ∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
      (∫ _v, (1 : ℝ) ∂boseCondensateMeasure p.2.1 u p.1.1 θ₀) = ρ ∧
        (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure p.2.1 u p.1.1 θ₀) = 2 * ρ * e₀ := by
  let T₀ : {T : ℝ // 0 < T} :=
    ⟨boseCondensateTemp D ρ e₀ θ₀, boseCondensateTemp_pos (by omega : 1 ≤ D) hρ he₀ hθ.ne⟩
  let m₀' : {m₀ : ℝ // 0 ≤ m₀} :=
    ⟨boseCondensateMass D ρ (boseCondensateTemp D ρ e₀ θ₀) θ₀, hm⟩
  refine ⟨(T₀, m₀'), (boseCondensateMeasure_moments_iff hD hρ he₀ hθ T₀.2 m₀'.2 u).mpr
    ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨⟨T, hT⟩, ⟨m₀, hm₀⟩⟩ hmatch
  obtain ⟨rfl, rfl⟩ := (boseCondensateMeasure_moments_iff hD hρ he₀ hθ hT hm₀ u).mp hmatch
  rfl

private lemma polylog_threshold_ratio_eq {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) :
    let T := boseCondensateTemp D ρ e₀ θ₀
    let M := (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * (riemannZeta ((D : ℝ) / 2)).re
    let A := |θ₀| * ρ * ((D : ℝ) / (4 * Real.pi * e₀)) ^ ((D : ℝ) / 2)
    let B := (Real.boseEinsteinIntegral ((D : ℝ) / 2) 1) ^ (1 + (D : ℝ) / 2) /
      (Real.boseEinsteinIntegral (((D + 2 : ℕ) : ℝ) / 2) 1) ^ ((D : ℝ) / 2)
    0 ≤ M / ρ ∧ 0 < A ∧ (0 : ℝ) < ((D + 2 : ℕ) : ℝ) / 2 ∧
      (M / ρ) ^ (((D + 2 : ℕ) : ℝ) / 2) = B / A := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hz1 := zeta_half_eq_polylog hD
  have hz2 := zeta_half_eq_polylog (n := D + 2) (by omega)
  have hzeta1_pos := zeta_half_pos hD
  have hZ₂ := (zeta_half_pos (n := D + 2) (by omega)).trans_eq hz2
  have hθa : 0 < |θ₀| := abs_pos.mpr hθ.ne
  have hT_pos := boseCondensateTemp_pos (by omega : 1 ≤ D) hρ he₀ hθ.ne
  set p : ℝ := (D : ℝ) / 2; set q : ℝ := ((D + 2 : ℕ) : ℝ) / 2
  set Z₁ := Real.boseEinsteinIntegral p 1; set Z₂ := Real.boseEinsteinIntegral q 1
  have hZ₁ : 0 < Z₁ := hzeta1_pos.trans_eq hz1
  set K : ℝ := (2 * Real.pi) ^ p
  have hK : 0 < K := by positivity
  have hqp : q = 1 + p := by dsimp [p, q]; push_cast; ring
  have hq_pos : 0 < q := by dsimp [q]; push_cast; positivity
  refine ⟨by positivity, by positivity, hq_pos, ?_⟩
  have hT_pow : (boseCondensateTemp D ρ e₀ θ₀) ^ q =
      2 * |θ₀| * ρ * e₀ / ((D : ℝ) * K * Z₂) := by
    have hrep := boseCondensateTemp_rpow_eq hD hρ he₀ hθ
    rw [hz2] at hrep; rw [eq_div_iff (by positivity)]
    field_simp [hθa.ne'] at hrep; dsimp [K]; linear_combination hrep
  have hT_pq : ((boseCondensateTemp D ρ e₀ θ₀) ^ p) ^ q =
      (2 * |θ₀| * ρ * e₀ / ((D : ℝ) * K * Z₂)) ^ p := by
    rw [← Real.rpow_mul hT_pos.le, mul_comm p q, Real.rpow_mul hT_pos.le, hT_pow]
  have hM_eq : (2 * Real.pi * boseCondensateTemp D ρ e₀ θ₀) ^ p / |θ₀| *
        (riemannZeta ((D : ℝ) / 2)).re / ρ =
      K * Z₁ / (|θ₀| * ρ) * (boseCondensateTemp D ρ e₀ θ₀) ^ p := by
    rw [hz1, Real.mul_rpow (by positivity) hT_pos.le]; dsimp [K]; ring
  have h2pi_pow : K ^ q / K ^ p = K := by
    dsimp [K]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_sub (by positivity), show p * q - p * p = p by rw [hqp]; ring]
  have htr_pow : (|θ₀| * ρ) ^ p / (|θ₀| * ρ) ^ q = (|θ₀| * ρ)⁻¹ := by
    rw [← Real.rpow_sub (by positivity), show p - q = -1 by rw [hqp]; ring, Real.rpow_neg_one]
  have hD_pow : ((D : ℝ) / (4 * Real.pi * e₀)) ^ p =
      (D : ℝ) ^ p / (K * (2 * e₀) ^ p) := by
    dsimp [K]
    rw [Real.div_rpow (by positivity) (by positivity),
      show (4 * Real.pi * e₀ : ℝ) = (2 * Real.pi) * (2 * e₀) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have hnum_p : (2 * |θ₀| * ρ * e₀) ^ p = (2 * e₀) ^ p * (|θ₀| * ρ) ^ p := by
    rw [show 2 * |θ₀| * ρ * e₀ = (2 * e₀) * (|θ₀| * ρ) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have hden_p : ((D : ℝ) * K * Z₂) ^ p = (D : ℝ) ^ p * K ^ p * Z₂ ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hfac_q : (K * Z₁ / (|θ₀| * ρ)) ^ q = K ^ q * Z₁ ^ q / (|θ₀| * ρ) ^ q := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [hM_eq, Real.mul_rpow (by positivity) (by positivity), hfac_q, hT_pq,
    Real.div_rpow (by positivity) (by positivity), hnum_p, hden_p, hD_pow]
  calc K ^ q * Z₁ ^ q / (|θ₀| * ρ) ^ q *
        ((2 * e₀) ^ p * (|θ₀| * ρ) ^ p / ((D : ℝ) ^ p * K ^ p * Z₂ ^ p))
      = ((K ^ q / K ^ p) * (2 * e₀) ^ p / (D : ℝ) ^ p) *
          ((|θ₀| * ρ) ^ p / (|θ₀| * ρ) ^ q) * (Z₁ ^ q / Z₂ ^ p) := by ring
    _ = (K * (2 * e₀) ^ p / (D : ℝ) ^ p) * (|θ₀| * ρ)⁻¹ *
          (Z₁ ^ (1 + p) / Z₂ ^ p) := by rw [h2pi_pow, htr_pow, hqp]
    _ = _ := by field_simp [hK.ne',
        (by positivity : (0 : ℝ) < (2 * e₀) ^ p), (by positivity : (0 : ℝ) < (D : ℝ) ^ p),
        hZ₂.ne', hθa.ne', hρ.ne']

/-- Non-negativity of `boseCondensateMass` is equivalent to the BEC threshold inequality. -/
theorem boseCondensateMass_nonneg_iff {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) :
    0 ≤ boseCondensateMass D ρ (boseCondensateTemp D ρ e₀ θ₀) θ₀ ↔
      |θ₀| * ρ * ((D : ℝ) / (4 * Real.pi * e₀)) ^ ((D : ℝ) / 2) ≥
        (Real.boseEinsteinIntegral ((D : ℝ) / 2) 1) ^ (1 + (D : ℝ) / 2) /
          (Real.boseEinsteinIntegral (((D + 2 : ℕ) : ℝ) / 2) 1) ^ ((D : ℝ) / 2) := by
  obtain ⟨hM_nn, hA_pos, hq_pos, hpow⟩ := polylog_threshold_ratio_eq hD hρ he₀ hθ
  rw [boseCondensateMass_def, sub_nonneg, ← div_le_one hρ,
    ← Real.rpow_le_rpow_iff hM_nn zero_le_one hq_pos, Real.one_rpow, hpow, div_le_one hA_pos]

/-- Strict positivity $m_0 > 0$ is equivalent to the strict BEC threshold inequality. -/
theorem boseCondensateMass_pos_iff {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) :
    0 < boseCondensateMass D ρ (boseCondensateTemp D ρ e₀ θ₀) θ₀ ↔
      |θ₀| * ρ * ((D : ℝ) / (4 * Real.pi * e₀)) ^ ((D : ℝ) / 2) >
        (Real.boseEinsteinIntegral ((D : ℝ) / 2) 1) ^ (1 + (D : ℝ) / 2) /
          (Real.boseEinsteinIntegral (((D + 2 : ℕ) : ℝ) / 2) 1) ^ ((D : ℝ) / 2) := by
  obtain ⟨hM_nn, hA_pos, hq_pos, hpow⟩ := polylog_threshold_ratio_eq hD hρ he₀ hθ
  rw [boseCondensateMass_def, sub_pos, ← div_lt_one hρ,
    ← Real.rpow_lt_rpow_iff hM_nn zero_le_one hq_pos, Real.one_rpow, hpow, div_lt_one hA_pos]

end RepairedParameters

/-! ### Section 4: Confirmed Paper Temperature Formula Discrepancy -/

section PaperErratum

/-- Paper temperature formula $T_{\mathrm{pap}} = \frac{2 \zeta(D/2)}{D \zeta((D+2)/2)} e_0$
omitting the condensate fraction $(1 - m_0 / \rho)$. -/
noncomputable def paperBoseCondensateTemp (D : ℕ) (e₀ : ℝ) : ℝ :=
  2 * (riemannZeta ((D : ℝ) / 2)).re /
    ((D : ℝ) * (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re) * e₀

/-- Unfolding identity for `paperBoseCondensateTemp`. -/
theorem paperBoseCondensateTemp_def (D : ℕ) (e₀ : ℝ) :
    paperBoseCondensateTemp D e₀ =
      2 * (riemannZeta ((D : ℝ) / 2)).re /
        ((D : ℝ) * (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re) * e₀ := by rfl

/-- Strict positivity of `paperBoseCondensateTemp` for $D \ge 3$ and $e_0 > 0$. -/
theorem paperBoseCondensateTemp_pos {D : ℕ} (hD : 3 ≤ D) {e₀ : ℝ} (he₀ : 0 < e₀) :
    0 < paperBoseCondensateTemp D e₀ := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have h1 := zeta_half_pos hD
  have h2 := zeta_half_pos (n := D + 2) (by omega)
  rw [paperBoseCondensateTemp_def]; positivity

/-- Centered kinetic energy of the BEC measure using `paperBoseCondensateTemp D e₀`: it equals
$2 (\rho - m_{0,\mathrm{pap}}) e_0$ rather than $2 \rho e_0$. -/
theorem integral_norm_sub_sq_paperBoseCondensateMeasure {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ}
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D))
    (hm : 0 ≤ boseCondensateMass D ρ (paperBoseCondensateTemp D e₀) θ₀) :
    (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure
        (boseCondensateMass D ρ (paperBoseCondensateTemp D e₀) θ₀) u
        (paperBoseCondensateTemp D e₀) θ₀) =
      2 * (ρ - boseCondensateMass D ρ (paperBoseCondensateTemp D e₀) θ₀) * e₀ := by
  let T := paperBoseCondensateTemp D e₀
  have hT := paperBoseCondensateTemp_pos hD he₀
  have hzeta2_ne := (zeta_half_pos (n := D + 2) (by omega)).ne'
  set Z₁ := (riemannZeta ((D : ℝ) / 2)).re
  set Z₂ := (riemannZeta (((D + 2 : ℕ) : ℝ) / 2)).re
  rw [integral_norm_sub_sq_boseCondensateMeasure_eq hD hm hT hθ u]
  have hT_pow : T ^ (((D + 2 : ℕ) : ℝ) / 2) = T ^ ((D : ℝ) / 2) * T := by
    rw [show (((D + 2 : ℕ) : ℝ) / 2) = (D : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add hT, Real.rpow_one]
  have hT_def : T = 2 * Z₁ / ((D : ℝ) * Z₂) * e₀ := by
    dsimp [T, Z₁, Z₂]; rw [paperBoseCondensateTemp_def]; push_cast; rfl
  have hcancel : (D : ℝ) * T * Z₂ = 2 * Z₁ * e₀ := by
    rw [hT_def]
    have hZ₂_ne : Z₂ ≠ 0 := by dsimp [Z₂]; exact hzeta2_ne
    field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast (by omega : D ≠ 0), hZ₂_ne]
  have hsub : ρ - boseCondensateMass D ρ T θ₀ =
      (2 * Real.pi * T) ^ ((D : ℝ) / 2) / |θ₀| * Z₁ := by
    rw [boseCondensateMass_def]; ring
  rw [hT_pow, hsub, Real.mul_rpow (by positivity) hT.le]
  linear_combination ((2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) / |θ₀|) * hcancel

/-- Strict energy shortfall of `paperBoseCondensateTemp` whenever $m_{0,\mathrm{pap}} > 0$
and $e_0 > 0$. -/
theorem integral_norm_sub_sq_paperBoseCondensateMeasure_lt {D : ℕ} (hD : 3 ≤ D) {ρ e₀ θ₀ : ℝ}
    (he₀ : 0 < e₀) (hθ : θ₀ < 0) (u : EuclideanSpace ℝ (Fin D))
    (hm : 0 < boseCondensateMass D ρ (paperBoseCondensateTemp D e₀) θ₀) :
    (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure
        (boseCondensateMass D ρ (paperBoseCondensateTemp D e₀) θ₀) u
        (paperBoseCondensateTemp D e₀) θ₀) < 2 * ρ * e₀ := by
  rw [integral_norm_sub_sq_paperBoseCondensateMeasure hD he₀ hθ u hm.le]; nlinarith

private lemma polylog_three_halves_one_lt : Real.boseEinsteinIntegral (3 / 2) 1 < 2.775 := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)
  have hshift := (hasSum_nat_add_iff' (f := f) 2).mpr
    (Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2))
  simp only [sum_range_succ, sum_range_zero, zero_add] at hshift
  have htail_le : Real.boseEinsteinIntegral (3 / 2) 1 - (f 0 + f 1) ≤ Real.sqrt 2 := by
    have hpt : ∀ n : ℕ, f (n + 2) ≤
        2 * ((Real.sqrt (n + 2 : ℝ))⁻¹ - (Real.sqrt (n + 3 : ℝ))⁻¹) := fun n ↦ by
      let a := Real.sqrt (n + 2 : ℝ); let b := Real.sqrt (n + 3 : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
      have ha2 : a ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (n : ℝ) + 3 := Real.sq_sqrt (by positivity)
      have hpow : ((n : ℝ) + 2 + 1) ^ (3 / 2 : ℝ) = b ^ 3 := by
        calc ((n : ℝ) + 2 + 1) ^ (3 / 2 : ℝ) = (((n : ℝ) + 3) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1 <;> norm_num; ring
          _ = b ^ 3 := by rw [← Real.sqrt_eq_rpow]
      have hab : a * b ≤ (n : ℝ) + 4 :=
        le_of_not_gt fun hlt ↦ by nlinarith [mul_pos ha_pos hb_pos]
      have hnum : 0 ≤ 2 * (b - a) * b ^ 2 - a :=
        nonneg_of_mul_nonneg_left (by nlinarith) (add_pos hb_pos ha_pos)
      have hf_eq : f (n + 2) = 1 / b ^ 3 := by dsimp [f]; push_cast; rw [hpow]
      rw [hf_eq, ← sub_nonneg, show 2 * (a⁻¹ - b⁻¹) - 1 / b ^ 3 =
          (2 * (b - a) * b ^ 2 - a) / (a * b ^ 3) by
        field_simp [ha_pos.ne', hb_pos.ne']]
      exact div_nonneg hnum (by positivity)
    refine le_of_tendsto hshift.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    calc ∑ n ∈ range N, f (n + 2)
        ≤ ∑ n ∈ range N, 2 * ((Real.sqrt (n + 2 : ℝ))⁻¹ - (Real.sqrt (n + 3 : ℝ))⁻¹) :=
          sum_le_sum fun n _ ↦ hpt n
      _ = 2 * ((Real.sqrt 2)⁻¹ - (Real.sqrt (N + 2 : ℝ))⁻¹) := by
          rw [← mul_sum]
          have htel := sum_range_sub' (fun k : ℕ ↦ (Real.sqrt (k + 2 : ℝ))⁻¹) N
          simp only [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, add_assoc] at htel ⊢
          norm_num at htel ⊢; rw [htel]
      _ ≤ 2 * (Real.sqrt 2)⁻¹ := by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N + 2 : ℝ))]
      _ = Real.sqrt 2 := by
          calc 2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
                rw [Real.mul_self_sqrt zero_le_two]
            _ = Real.sqrt 2 := by
                rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', mul_one]
  have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hf1 : f 1 = Real.sqrt 2 / 4 := by
    dsimp [f]; norm_num; rw [h232, inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    linarith [Real.mul_self_sqrt zero_le_two]
  have hs2_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [show f 0 = 1 by simp [f], hf1] at htail_le; linarith

private lemma polylog_five_halves_one_gt : (1.17 : ℝ) < Real.boseEinsteinIntegral (5 / 2) 1 := by
  have hsum := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 5 / 2)
  have hge := hsum.summable.sum_le_tsum (range 2) fun k _ ↦ by positivity
  rw [hsum.tsum_eq] at hge
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Real.one_rpow, div_one] at hge
  have h2_52 : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_two, ← Real.sqrt_eq_rpow]; norm_num
  have hs2_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hterm : (0.17 : ℝ) < 1 / (2 : ℝ) ^ (5 / 2 : ℝ) := by
    rw [h2_52, lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- Explicit $D = 3$ counterexample (`θ₀ = -1`, `e₀ = 1`, `ρ = 100`) showing
`paperBoseCondensateTemp` produces `m₀_pap > 0` while failing energy conservation. -/
theorem paperBoseCondensateTemp_counterexample_three (u : EuclideanSpace ℝ (Fin 3)) :
    let T_pap := paperBoseCondensateTemp 3 1
    let m₀_pap := boseCondensateMass 3 100 T_pap (-1)
    0 < T_pap ∧ 0 < m₀_pap ∧
      (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀_pap u T_pap (-1)) = 100 ∧
      (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀_pap u T_pap (-1)) ≠ 2 * 100 * 1 := by
  have hz32 : (riemannZeta (((3 : ℕ) : ℝ) / 2)).re = Real.boseEinsteinIntegral (3 / 2) 1 := by
    rw [zeta_half_eq_polylog (le_refl 3)]; norm_num
  have hz52 : (riemannZeta (((3 + 2 : ℕ) : ℝ) / 2)).re = Real.boseEinsteinIntegral (5 / 2) 1 := by
    rw [zeta_half_eq_polylog (by omega : 3 ≤ 3 + 2)]; norm_num
  have hz32_pos : 0 < Real.boseEinsteinIntegral (3 / 2) 1 :=
    Real.boseEinsteinIntegral_one_right_pos (by norm_num)
  have hz32_lt := polylog_three_halves_one_lt
  have hz52_gt := polylog_five_halves_one_gt
  let T_pap := paperBoseCondensateTemp 3 1
  let m₀_pap := boseCondensateMass 3 100 T_pap (-1)
  have hT_pos : 0 < T_pap := paperBoseCondensateTemp_pos (by omega) zero_lt_one
  have hT_lt : T_pap < 5.55 / 3.51 := by
    dsimp [T_pap]; rw [paperBoseCondensateTemp_def, hz32, hz52, Nat.cast_ofNat, mul_one]
    exact div_lt_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  have h2piT_lt : 2 * Real.pi * T_pap < 10 :=
    (mul_lt_mul (mul_lt_mul_of_pos_left Real.pi_lt_d2 zero_lt_two) hT_lt.le hT_pos
      (by positivity)).trans (by norm_num)
  have h10_pow : (10 : ℝ) ^ ((3 : ℝ) / 2) < 32 := by
    have hs10 : Real.sqrt 10 < 3.2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]; linarith
  have hpow_lt : (2 * Real.pi * T_pap) ^ (((3 : ℕ) : ℝ) / 2) < 32 := by
    rw [Nat.cast_ofNat]
    exact (Real.rpow_lt_rpow (by positivity) h2piT_lt (by norm_num)).trans h10_pow
  have hm_pos : 0 < m₀_pap := by
    dsimp [m₀_pap]; rw [boseCondensateMass_def, hz32, show |(-1 : ℝ)| = 1 by norm_num, div_one]
    have hpow_pos : 0 < (2 * Real.pi * T_pap) ^ (((3 : ℕ) : ℝ) / 2) := by positivity
    nlinarith
  refine ⟨hT_pos, hm_pos, ?_, ?_⟩
  · rw [integral_one_boseCondensateMeasure (by omega) hm_pos.le hT_pos (by norm_num) u]
    exact sub_add_cancel _ _
  · exact (integral_norm_sub_sq_paperBoseCondensateMeasure_lt (by omega) zero_lt_one
      (by norm_num) u hm_pos).ne

end PaperErratum

/-! ### Section 5: Conservation Laws, Measure-Valued BGK $H$-Theorem, and Non-Vacuity -/

section ConservationAndHTheorem

variable {D : ℕ}

/-- Moment-matching relation between `boseCondensateMeasure` and a velocity distribution $f$. -/
def MatchesCondensateMoments (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (boseCondensateMeasure m₀ u T θ₀).real Set.univ = ∫ v, f v ∧
    (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) = ∫ v, f v • v ∧
    (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) = ∫ v, ‖v - u‖ ^ 2 * f v

/-- Unfolding equivalence for `MatchesCondensateMoments`. -/
theorem matchesCondensateMoments_def (m₀ : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    MatchesCondensateMoments m₀ u T θ₀ f ↔
      (boseCondensateMeasure m₀ u T θ₀).real Set.univ = ∫ v, f v ∧
        (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) = ∫ v, f v • v ∧
        (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) =
          ∫ v, ‖v - u‖ ^ 2 * f v := by rfl

@[simp, grind =]
lemma matchesCondensateMoments_iff {m₀ : ℝ} {u : EuclideanSpace ℝ (Fin D)} {T θ₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} :
    MatchesCondensateMoments m₀ u T θ₀ f ↔
      (boseCondensateMeasure m₀ u T θ₀).real Set.univ = ∫ v, f v ∧
        (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) = ∫ v, f v • v ∧
        (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) =
          ∫ v, ‖v - u‖ ^ 2 * f v := by rfl

/-- Collisional conservation of total mass under `MatchesCondensateMoments`. -/
theorem integral_boseCondensate_mass_sub_eq_zero {m₀ T θ₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin D)} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesCondensateMoments m₀ u T θ₀ f) :
    (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀) - ∫ v, (1 : ℝ) * f v = 0 := by
  simp only [integral_const, smul_eq_mul, mul_one, one_mul]; rw [hmom.1, sub_self]

/-- Collisional conservation of $d$-th momentum component under `MatchesCondensateMoments`. -/
theorem integral_boseCondensate_coord_sub_eq_zero (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) {u : EuclideanSpace ℝ (Fin D)} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesCondensateMoments m₀ u T θ₀ f)
    (hfvi : Integrable (fun v ↦ f v • v) volume) (d : Fin D) :
    (∫ v, v d ∂boseCondensateMeasure m₀ u T θ₀) - ∫ v, v d * f v = 0 := by
  have hint_id : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v)
      (boseCondensateMeasure m₀ u T θ₀) := by
    rw [integrable_boseCondensateMeasure_iff hT hθ u]
    exact integrable_smul_criticalBoseMaxwellian hD hT hθ u
  have h1 := ((EuclideanSpace.proj d).integral_comp_comm hint_id).symm
  have h2 := ((EuclideanSpace.proj d).integral_comp_comm hfvi).symm
  change (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) d =
    ∫ v, v d ∂boseCondensateMeasure m₀ u T θ₀ at h1
  change (∫ v, f v • v) d = ∫ v, f v * v d at h2
  have hcomm : (∫ v, v d * f v) = ∫ v, f v * v d :=
    integral_congr_ae (Eventually.of_forall fun v ↦ mul_comm _ _)
  rw [← h1, hcomm, ← h2, hmom.2.1, sub_self]

private lemma integral_norm_sq_expand {D : ℕ} (u : EuclideanSpace ℝ (Fin D))
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hgi : Integrable g volume)
    (hgvi : Integrable (fun v ↦ g v • v) volume)
    (hg2i : Integrable (fun v ↦ ‖v‖ ^ 2 * g v) volume) :
    (∫ v, ‖v‖ ^ 2 * g v) = (∫ v, ‖v - u‖ ^ 2 * g v) +
      2 * inner ℝ u (∫ v, g v • v) - ‖u‖ ^ 2 * ∫ v, g v := by
  have h1 : Integrable (fun v ↦ g v * inner ℝ u v) volume :=
    ((innerSL ℝ u).integrable_comp hgvi).congr
      (Eventually.of_forall fun v ↦ by simp [innerSL_apply_apply])
  have h2 : Integrable (fun v ↦ 2 * (g v * inner ℝ u v)) volume := h1.const_mul 2
  have hc_int : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) volume := by
    rw [show (fun v ↦ ‖v - u‖ ^ 2 * g v) = fun v ↦
        (‖v‖ ^ 2 * g v - 2 * (g v * inner ℝ u v)) + ‖u‖ ^ 2 * g v by
      ext v; rw [norm_sub_sq_real, real_inner_comm]; ring]
    exact (hg2i.sub h2).add (hgi.const_mul _)
  have hinner : (∫ v, g v * inner ℝ u v) = inner ℝ u (∫ v, g v • v) := by
    simpa [innerSL_apply_apply] using (innerSL ℝ u).integral_comp_comm hgvi
  have hsum_int : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v + 2 * (g v * inner ℝ u v)) volume :=
    hc_int.add h2
  rw [show (fun v ↦ ‖v‖ ^ 2 * g v) = fun v ↦
      (‖v - u‖ ^ 2 * g v + 2 * (g v * inner ℝ u v)) - ‖u‖ ^ 2 * g v by
    ext v; rw [norm_sub_sq_real, real_inner_comm]; ring,
    integral_sub hsum_int (hgi.const_mul _), integral_add hc_int h2,
    integral_const_mul, integral_const_mul, hinner]

/-- Collisional conservation of total kinetic energy under `MatchesCondensateMoments`. -/
theorem integral_boseCondensate_norm_sq_sub_eq_zero (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) {u : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hmom : MatchesCondensateMoments m₀ u T θ₀ f)
    (hfi : Integrable f volume) (hfvi : Integrable (fun v ↦ f v • v) volume)
    (hf2i : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume) :
    (∫ v, ‖v‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) - ∫ v, ‖v‖ ^ 2 * f v = 0 := by
  have hM2_eq : (fun v ↦ ‖v‖ ^ 2 * criticalBoseMaxwellian u T θ₀ v) =
      fun v ↦ criticalBoseMaxwellian u T θ₀ v * ‖v‖ ^ 2 := by ext v; ring
  have hM2i : Integrable (fun v ↦ ‖v‖ ^ 2 * criticalBoseMaxwellian u T θ₀ v) volume := by
    rw [hM2_eq]; exact integrable_mul_norm_sq_criticalBoseMaxwellian hD hT hθ u
  have hM_rel := integral_norm_sq_expand u (integrable_criticalBoseMaxwellian hD hT hθ u)
    (integrable_smul_criticalBoseMaxwellian hD hT hθ u) hM2i
  have hf_rel := integral_norm_sq_expand u hfi hfvi hf2i
  have hμ_mass : m₀ + ∫ v, criticalBoseMaxwellian u T θ₀ v =
      (boseCondensateMeasure m₀ u T θ₀).real Set.univ := by
    rw [boseCondensateMeasure_real_univ hD hm₀ hT hθ u, ← macroDensity_def,
      macroDensity_criticalBoseMaxwellian hD hT hθ u]
  have hμ_mom : m₀ • u + ∫ v, criticalBoseMaxwellian u T θ₀ v • v =
      ∫ v, v ∂boseCondensateMeasure m₀ u T θ₀ := by
    rw [integral_id_boseCondensateMeasure hD hm₀ hT hθ u,
      integral_smul_criticalBoseMaxwellian hD hT hθ u,
      macroDensity_criticalBoseMaxwellian hD hT hθ u, add_smul]
  rw [integral_boseCondensateMeasure hm₀ hT hθ u hM2i,
    hM_rel, ← integral_norm_sub_sq_boseCondensateMeasure hD hm₀ hT hθ u,
    show m₀ * ‖u‖ ^ 2 + ((∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) +
        2 * inner ℝ u (∫ v, criticalBoseMaxwellian u T θ₀ v • v) -
        ‖u‖ ^ 2 * ∫ v, criticalBoseMaxwellian u T θ₀ v) =
      (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) +
        2 * inner ℝ u (m₀ • u + ∫ v, criticalBoseMaxwellian u T θ₀ v • v) -
        ‖u‖ ^ 2 * (m₀ + ∫ v, criticalBoseMaxwellian u T θ₀ v) by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring,
    hμ_mom, hμ_mass, hmom.1, hmom.2.1, hmom.2.2, ← hf_rel, sub_self]

private lemma sub_mul_log_quantumRatio_nonpos {θ₀ a b : ℝ} (ha : 0 < a) (haθ : 0 < 1 - θ₀ * a)
    (hb : 0 < b) (hbθ : 0 < 1 - θ₀ * b) :
    (a - b) * (Real.log (b / (1 - θ₀ * b)) - Real.log (a / (1 - θ₀ * a))) ≤ 0 ∧
      ((a - b) * (Real.log (b / (1 - θ₀ * b)) - Real.log (a / (1 - θ₀ * a))) = 0 ↔ b = a) := by
  let qa := a / (1 - θ₀ * a); let qb := b / (1 - θ₀ * b)
  have hsub : (qa - qb) * (Real.log qb - Real.log qa) ≤ 0 ∧
      ((qa - qb) * (Real.log qb - Real.log qa) = 0 ↔ qb = qa) := by
    refine ⟨?_, ⟨fun h0 ↦ ?_, fun h ↦ by rw [h]; simp⟩⟩ <;>
    · rcases lt_trichotomy qa qb with hlt | heq | hgt
      · nlinarith [Real.log_lt_log (div_pos ha haθ) hlt]
      · simp [heq]
      · nlinarith [Real.log_lt_log (div_pos hb hbθ) hgt]
  have hden : 0 < (1 - θ₀ * a) * (1 - θ₀ * b) := mul_pos haθ hbθ
  have hprod : (qa - qb) * (Real.log qb - Real.log qa) =
      ((a - b) * (Real.log qb - Real.log qa)) / ((1 - θ₀ * a) * (1 - θ₀ * b)) := by
    dsimp [qa, qb]; rw [div_sub_div a b haθ.ne' hbθ.ne']; ring
  rw [hprod] at hsub
  refine ⟨by by_contra hpos; push Not at hpos; linarith [div_pos hpos hden],
    ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩⟩
  have hq : qa = qb := ((hsub.2).mp (by rw [h0, zero_div])).symm
  dsimp [qa, qb] at hq
  rw [← sub_eq_zero, div_sub_div a b haθ.ne' hbθ.ne', div_eq_zero_iff] at hq
  rcases hq with hnum | hd
  · linarith [show a * (1 - θ₀ * b) - (1 - θ₀ * a) * b = a - b by ring]
  · exact absurd hd hden.ne'

private lemma quantumEntropyVarphi_sub_log_neg {θ₀ : ℝ} (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (u : EuclideanSpace ℝ (Fin D)) (hfu : 0 < f u) :
    quantumEntropyVarphi θ₀ f u - Real.log (-θ₀⁻¹) < 0 := by
  have hden : 0 < 1 - θ₀ * f u := by nlinarith
  have hlt : f u / (1 - θ₀ * f u) < -θ₀⁻¹ := by
    rw [div_lt_iff₀ hden]
    have : (-θ₀⁻¹) * (1 - θ₀ * f u) = -θ₀⁻¹ + f u := by field_simp [hθ.ne]; ring
    linarith [neg_pos.mpr (inv_lt_zero.mpr hθ)]
  rw [quantumEntropyVarphi_apply, sub_lt_zero]
  exact Real.log_lt_log (div_pos hfu hden) hlt

private lemma boseCondensate_entropy_decomp (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) {u : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_pos : ∀ v, 0 < f v)
    (hmom : MatchesCondensateMoments m₀ u T θ₀ f)
    (hfi : Integrable f volume) (hf2i : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) volume)
    (hφMi : Integrable (fun v ↦ quantumEntropyVarphi θ₀ f v * criticalBoseMaxwellian u T θ₀ v)
      volume)
    (hφfi : Integrable (fun v ↦ f v * quantumEntropyVarphi θ₀ f v) volume) :
    let M := criticalBoseMaxwellian u T θ₀
    let ψ₀ := fun v : EuclideanSpace ℝ (Fin D) ↦ Real.log (-θ₀⁻¹) - ‖v - u‖ ^ 2 / (2 * T)
    let W := fun v : EuclideanSpace ℝ (Fin D) ↦
      -(M v - f v) * (quantumEntropyVarphi θ₀ f v - ψ₀ v)
    Integrable W volume ∧ (∀ᵐ v ∂volume, 0 ≤ W v ∧ (W v = 0 ↔ f v = M v)) ∧
      (∫ v, quantumEntropyVarphi θ₀ f v ∂boseCondensateMeasure m₀ u T θ₀) -
          (∫ v, f v * quantumEntropyVarphi θ₀ f v) =
        m₀ * (quantumEntropyVarphi θ₀ f u - Real.log (-θ₀⁻¹)) - ∫ v, W v := by
  let M := criticalBoseMaxwellian u T θ₀
  let ψ₀ : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ Real.log (-θ₀⁻¹) - ‖v - u‖ ^ 2 / (2 * T)
  have hM := integrable_criticalBoseMaxwellian hD hT hθ u
  have hM2 := integrable_norm_sub_sq_mul_criticalBoseMaxwellian hD hT hθ u
  have hψM : Integrable (fun v ↦ ψ₀ v * M v) volume := by
    rw [show (fun v ↦ ψ₀ v * M v) =
        fun v ↦ Real.log (-θ₀⁻¹) * M v - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * M v) by
      ext v; dsimp [ψ₀]; ring]
    exact (hM.const_mul _).sub (hM2.const_mul _)
  have hψf : Integrable (fun v ↦ f v * ψ₀ v) volume := by
    rw [show (fun v ↦ f v * ψ₀ v) =
        fun v ↦ Real.log (-θ₀⁻¹) * f v - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * f v) by
      ext v; dsimp [ψ₀]; ring]
    exact (hfi.const_mul _).sub (hf2i.const_mul _)
  have hψ_cons : (∫ v, ψ₀ v ∂boseCondensateMeasure m₀ u T θ₀) = ∫ v, f v * ψ₀ v := by
    rw [integral_boseCondensateMeasure hm₀ hT hθ u hψM]
    have hL : m₀ * ψ₀ u + ∫ v, ψ₀ v * M v =
        Real.log (-θ₀⁻¹) * (boseCondensateMeasure m₀ u T θ₀).real Set.univ -
          (2 * T)⁻¹ * (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) := by
      rw [show (fun v ↦ ψ₀ v * M v) =
          fun v ↦ Real.log (-θ₀⁻¹) * M v - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * M v) by
        ext v; dsimp [ψ₀]; ring,
        integral_sub (hM.const_mul _) (hM2.const_mul _), integral_const_mul, integral_const_mul,
        ← macroDensity_def, macroDensity_criticalBoseMaxwellian hD hT hθ u,
        boseCondensateMeasure_real_univ hD hm₀ hT hθ u,
        integral_norm_sub_sq_boseCondensateMeasure hD hm₀ hT hθ u]
      dsimp [ψ₀]; simp; ring
    have hR : ∫ v, f v * ψ₀ v =
        Real.log (-θ₀⁻¹) * (∫ v, f v) - (2 * T)⁻¹ * (∫ v, ‖v - u‖ ^ 2 * f v) := by
      rw [show (fun v ↦ f v * ψ₀ v) =
          fun v ↦ Real.log (-θ₀⁻¹) * f v - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * f v) by
        ext v; dsimp [ψ₀]; ring,
        integral_sub (hfi.const_mul _) (hf2i.const_mul _), integral_const_mul, integral_const_mul]
    rw [hL, hR, hmom.1, hmom.2.2]
  let W : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ -(M v - f v) * (quantumEntropyVarphi θ₀ f v - ψ₀ v)
  have hW_eq : W = fun v ↦ (f v * quantumEntropyVarphi θ₀ f v -
      quantumEntropyVarphi θ₀ f v * M v) - (f v * ψ₀ v - ψ₀ v * M v) := by
    ext v; dsimp [W]; ring
  have hW_int : Integrable W volume := by
    rw [hW_eq]; exact (hφfi.sub hφMi).sub (hψf.sub hψM)
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have hW_ae : ∀ᵐ v ∂volume, 0 ≤ W v ∧ (W v = 0 ↔ f v = M v) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with v hv
    have hvu : v ≠ u := mem_compl_singleton_iff.mp hv
    have hM_pos : 0 < M v := criticalBoseMaxwellian_pos hT hθ u hvu
    have hden : 0 < (-θ₀⁻¹)⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀ := by
      have hexp := Real.one_lt_exp_iff.mpr
        (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvu)))
          (mul_pos zero_lt_two hT))
      rw [inv_neg, inv_inv]; nlinarith
    have hφM : quantumEntropyVarphi θ₀ M v = ψ₀ v := by
      dsimp [M, ψ₀]; rw [criticalBoseMaxwellian_def]
      exact quantumEntropyVarphi_quantumMaxwellian (neg_pos.mpr (inv_lt_zero.mpr hθ)) u T θ₀ hden
    obtain ⟨hnonpos, heq_iff⟩ := sub_mul_log_quantumRatio_nonpos (θ₀ := θ₀)
      hM_pos (by nlinarith [hM_pos, hθ]) (hf_pos v) (by nlinarith [hf_pos v, hθ])
    dsimp [W]; rw [← hφM, neg_mul]
    simp only [quantumEntropyVarphi_apply, neg_nonneg, neg_eq_zero]
    exact ⟨hnonpos, heq_iff⟩
  refine ⟨hW_int, hW_ae, ?_⟩
  have h1 : Integrable (fun v ↦ f v * quantumEntropyVarphi θ₀ f v -
      quantumEntropyVarphi θ₀ f v * M v) volume := hφfi.sub hφMi
  have h2 : Integrable (fun v ↦ f v * ψ₀ v - ψ₀ v * M v) volume := hψf.sub hψM
  have hW_int_val : (∫ v, W v) = (∫ v, f v * quantumEntropyVarphi θ₀ f v) -
      (∫ v, quantumEntropyVarphi θ₀ f v * M v) -
      ((∫ v, f v * ψ₀ v) - ∫ v, ψ₀ v * M v) := by
    rw [hW_eq, integral_sub h1 h2, integral_sub hφfi hφMi, integral_sub hψf hψM]
  rw [integral_boseCondensateMeasure hm₀ hT hθ u hφMi, hW_int_val, ← hψ_cons,
    integral_boseCondensateMeasure hm₀ hT hθ u hψM,
    show ψ₀ u = Real.log (-θ₀⁻¹) by dsimp [ψ₀]; simp]
  ring

/-- Measure-valued quantum BGK $H$-theorem for `boseCondensateMeasure`. -/
theorem integral_boseCondensate_entropy_sub_nonpos (hD : 3 ≤ D) {m₀ T θ₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hT : 0 < T) (hθ : θ₀ < 0) {u : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_pos : ∀ v, 0 < f v)
    (hmom : MatchesCondensateMoments m₀ u T θ₀ f)
    (hfi : Integrable f volume) (hf2i : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) volume)
    (hφMi : Integrable (fun v ↦ quantumEntropyVarphi θ₀ f v * criticalBoseMaxwellian u T θ₀ v)
      volume)
    (hφfi : Integrable (fun v ↦ f v * quantumEntropyVarphi θ₀ f v) volume) :
    (∫ v, quantumEntropyVarphi θ₀ f v ∂boseCondensateMeasure m₀ u T θ₀) -
      (∫ v, f v * quantumEntropyVarphi θ₀ f v) ≤ 0 := by
  obtain ⟨_, hW_ae, hdiff⟩ :=
    boseCondensate_entropy_decomp hD hm₀ hT hθ hf_pos hmom hfi hf2i hφMi hφfi
  have h1 := mul_nonpos_of_nonneg_of_nonpos hm₀
    (quantumEntropyVarphi_sub_log_neg hθ u (hf_pos u)).le
  have h2 : 0 ≤ ∫ v, -(criticalBoseMaxwellian u T θ₀ v - f v) *
      (quantumEntropyVarphi θ₀ f v - (Real.log (-θ₀⁻¹) - ‖v - u‖ ^ 2 / (2 * T))) :=
    integral_nonneg_of_ae (hW_ae.mono fun _ hv ↦ hv.1)
  linarith

/-- Equilibrium characterization for the BEC quantum BGK $H$-theorem: entropy production
vanishes if and only if $m_0 = 0$ and $f = \mathcal{M}_{\mathrm{crit}}$ almost everywhere. -/
theorem integral_boseCondensate_entropy_sub_eq_zero_iff (hD : 3 ≤ D) {m₀ T θ₀ : ℝ}
    (hm₀ : 0 ≤ m₀) (hT : 0 < T) (hθ : θ₀ < 0) {u : EuclideanSpace ℝ (Fin D)}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_pos : ∀ v, 0 < f v)
    (hmom : MatchesCondensateMoments m₀ u T θ₀ f)
    (hfi : Integrable f volume) (hf2i : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) volume)
    (hφMi : Integrable (fun v ↦ quantumEntropyVarphi θ₀ f v * criticalBoseMaxwellian u T θ₀ v)
      volume)
    (hφfi : Integrable (fun v ↦ f v * quantumEntropyVarphi θ₀ f v) volume) :
    ((∫ v, quantumEntropyVarphi θ₀ f v ∂boseCondensateMeasure m₀ u T θ₀) -
        (∫ v, f v * quantumEntropyVarphi θ₀ f v) = 0) ↔
      m₀ = 0 ∧ f =ᵐ[volume] criticalBoseMaxwellian u T θ₀ := by
  constructor
  · intro hzero
    obtain ⟨hW_int, hW_ae, hdiff⟩ :=
      boseCondensate_entropy_decomp hD hm₀ hT hθ hf_pos hmom hfi hf2i hφMi hφfi
    have h1 := mul_nonpos_of_nonneg_of_nonpos hm₀
      (quantumEntropyVarphi_sub_log_neg hθ u (hf_pos u)).le
    have h2 : 0 ≤ ∫ v, -(criticalBoseMaxwellian u T θ₀ v - f v) *
        (quantumEntropyVarphi θ₀ f v - (Real.log (-θ₀⁻¹) - ‖v - u‖ ^ 2 / (2 * T))) :=
      integral_nonneg_of_ae (hW_ae.mono fun _ hv ↦ hv.1)
    have h1_zero : m₀ * (quantumEntropyVarphi θ₀ f u - Real.log (-θ₀⁻¹)) = 0 := by linarith
    have h2_zero : (∫ v, -(criticalBoseMaxwellian u T θ₀ v - f v) *
        (quantumEntropyVarphi θ₀ f v - (Real.log (-θ₀⁻¹) - ‖v - u‖ ^ 2 / (2 * T)))) = 0 := by
      linarith
    have hm_eq0 : m₀ = 0 := (mul_eq_zero.mp h1_zero).resolve_right
      (quantumEntropyVarphi_sub_log_neg hθ u (hf_pos u)).ne
    have hW_zero := (integral_eq_zero_iff_of_nonneg_ae (hW_ae.mono fun _ hv ↦ hv.1)
      hW_int).mp h2_zero
    refine ⟨hm_eq0, ?_⟩
    filter_upwards [hW_ae, hW_zero] with v hv hv0 using hv.2.mp hv0
  · rintro ⟨rfl, hae⟩
    rw [integral_boseCondensateMeasure hm₀ hT hθ u hφMi, zero_mul, zero_add]
    have hcongr : (fun v ↦ quantumEntropyVarphi θ₀ f v * criticalBoseMaxwellian u T θ₀ v) =ᵐ[volume]
        fun v ↦ f v * quantumEntropyVarphi θ₀ f v :=
      hae.mono fun v hv ↦ by dsimp only; rw [hv, mul_comm]
    rw [integral_congr_ae hcongr, sub_self]

/-- Intended-domain non-vacuity witness at `D = 3`, `θ₀ = -1`, `u = 0`, `ρ = 100`, `e₀ = 1`
with `f = MeasureTheory.globalMaxwellian 100 0 (2 / 3)`: strictly positive `m₀`, full
integrability and moment matching, and strict entropy production `< 0`. -/
theorem boseCondensate_hTheorem_nonvacuity :
    let u : EuclideanSpace ℝ (Fin 3) := 0
    let f := MeasureTheory.globalMaxwellian 100 u (2 / 3)
    let T := boseCondensateTemp 3 100 1 (-1)
    let m₀ := boseCondensateMass 3 100 T (-1)
    0 < T ∧ 0 < m₀ ∧ (∀ v, 0 < f v) ∧ MatchesCondensateMoments m₀ u T (-1) f ∧
      Integrable f volume ∧ Integrable (fun v ↦ f v • v) volume ∧
      Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) volume ∧
      Integrable (fun v ↦ quantumEntropyVarphi (-1) f v * criticalBoseMaxwellian u T (-1) v)
        volume ∧
      Integrable (fun v ↦ f v * quantumEntropyVarphi (-1) f v) volume ∧
      (∫ v, quantumEntropyVarphi (-1) f v ∂boseCondensateMeasure m₀ u T (-1)) -
        (∫ v, f v * quantumEntropyVarphi (-1) f v) < 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := 0
  let f := MeasureTheory.globalMaxwellian 100 u (2 / 3)
  let T := boseCondensateTemp 3 100 1 (-1)
  let m₀ := boseCondensateMass 3 100 T (-1)
  have hT_pos : 0 < T :=
    boseCondensateTemp_pos (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hm₀_pos : 0 < m₀ := by
    dsimp [m₀, T]
    rw [boseCondensateMass_pos_iff (by omega) (by norm_num) (by norm_num) (by norm_num)]
    have hL1_pos := Real.boseEinsteinIntegral_one_right_pos (by norm_num : (1 : ℝ) < 3 / 2)
    have hL1_lt := polylog_three_halves_one_lt; have hL2_gt := polylog_five_halves_one_gt
    have hnum_lt : (Real.boseEinsteinIntegral (3 / 2) 1) ^ (1 + (3 : ℝ) / 2) < 12.87 := by
      have hsq := pow_lt_pow_left₀ hL1_lt hL1_pos.le (by norm_num : 2 ≠ 0)
      have hrt : Real.sqrt (Real.boseEinsteinIntegral (3 / 2) 1) < 1.67 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      rw [show (1 + (3 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hL1_pos,
        Real.rpow_two, ← Real.sqrt_eq_rpow]; nlinarith
    have hden_gt : (1.2636 : ℝ) < (Real.boseEinsteinIntegral (5 / 2) 1) ^ ((3 : ℝ) / 2) := by
      have hrt : (1.08 : ℝ) < Real.sqrt (Real.boseEinsteinIntegral (5 / 2) 1) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith : 0 < Real.boseEinsteinIntegral (5 / 2) 1),
        Real.rpow_one, ← Real.sqrt_eq_rpow]; nlinarith
    have hrhs : (Real.boseEinsteinIntegral (3 / 2) 1) ^ (1 + (3 : ℝ) / 2) /
        (Real.boseEinsteinIntegral (5 / 2) 1) ^ ((3 : ℝ) / 2) < 11 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hlhs : (11 : ℝ) < |-1| * 100 * ((3 : ℝ) / (4 * Real.pi * 1)) ^ ((3 : ℝ) / 2) := by
      have hpi : 4 * Real.pi < 12.6 := by linarith [Real.pi_lt_d2]
      have hfrac : (5 / 21 : ℝ) < 3 / (4 * Real.pi * 1) := by
        rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by positivity) one_pos)]; linarith
      have hrt : (12 / 25 : ℝ) < Real.sqrt (3 / (4 * Real.pi * 1)) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow, abs_of_neg (by norm_num : (-1 : ℝ) < 0)]
      nlinarith
    exact hrhs.trans hlhs
  let z₀ : ℝ := 100 * (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2)
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; positivity
  have hθz₀ : 0 < z₀⁻¹ + (0 : ℝ) := by rw [add_zero]; exact inv_pos.mpr hz₀_pos
  have hf_eq : f = quantumMaxwellian z₀ 0 (2 / 3) 0 := by
    ext v; exact (quantumMaxwellian_zero_eq_globalMaxwellian 100 0 (2 / 3) v).symm
  have hf_pos : ∀ v, 0 < f v := fun v ↦ by
    rw [hf_eq]; exact quantumMaxwellian_pos hz₀_pos (by norm_num) hθz₀ 0 v
  have hfi : Integrable f volume := by
    rw [hf_eq]; exact integrable_quantumMaxwellian hz₀_pos (by norm_num) hθz₀ 0
  have hfvi : Integrable (fun v ↦ f v • v) volume := by
    have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - 0‖ ^ 1 * f v) volume := by
      simpa [hf_eq] using
        integrable_norm_sub_pow_mul_quantumMaxwellian hz₀_pos (by norm_num) hθz₀ 0 1
    refine hdom.mono' (by rw [hf_eq]; exact ((continuous_quantumMaxwellian hz₀_pos (by norm_num)
      hθz₀ 0).smul continuous_id).aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf_pos v).le, pow_one, sub_zero, mul_comm]
  have hf2i : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) volume := by
    simpa [u, hf_eq] using
      integrable_norm_sub_pow_mul_quantumMaxwellian hz₀_pos (by norm_num) hθz₀ 0 2
  have hpi_cancel : (2 * Real.pi * (2 / 3)) ^ ((3 : ℝ) / 2) *
      (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
  have hf_mass : (∫ v, f v) = 100 := by
    have hm := maxwellianMonomialMoment_zero_theta (D := 3) (ρ := 100) (T := 2 / 3) (α := 0)
      (by norm_num) (by norm_num) (fun _ ↦ Even.zero)
    rw [maxwellianMonomialMoment_def] at hm
    simp only [velocityMonomial_zero, mul_one, multiHalfGamma_zero, Pi.zero_apply,
      sum_const_zero, Nat.cast_zero, zero_add] at hm
    norm_num at hm
    rw [show (-(3 / 2 : ℝ)) = -(3 : ℝ) / 2 by ring] at hm
    rw [hf_eq]; dsimp [z₀]; rw [hm]
    calc Real.pi ^ (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ (3 / 2 : ℝ) *
          (100 * (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2))
        = 100 * ((2 * Real.pi * (2 / 3)) ^ ((3 : ℝ) / 2) *
            (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2)) := by
          rw [← Real.mul_rpow Real.pi_pos.le (by positivity),
            show Real.pi * (4 / 3) = 2 * Real.pi * (2 / 3) by ring,
            show (3 / 2 : ℝ) = (3 : ℝ) / 2 by rfl]; ring
      _ = 100 := by rw [hpi_cancel, mul_one]
  have hf_mom : (∫ v, f v • v) = 0 := by
    have hv := macroVelocity_quantumMaxwellian hz₀_pos (by norm_num : (0 : ℝ) < 2 / 3)
      hθz₀ (0 : EuclideanSpace ℝ (Fin 3))
    rw [macroVelocity_def, ← hf_eq, smul_eq_zero] at hv
    exact hv.resolve_left (by rw [macroDensity_def, hf_mass]; norm_num)
  have hf_en : (∫ v, ‖v - u‖ ^ 2 * f v) = 200 := by
    have hsum : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2 * f v) =
        fun v ↦ ∑ k : Fin 3, quantumMaxwellian z₀ 0 (2 / 3) 0 v *
          velocityMonomial (Pi.single k 2) v := by
      ext v; dsimp [u]; rw [sub_zero, ← mul_sum, EuclideanSpace.norm_sq_eq, mul_comm, hf_eq]
      congr 1; exact sum_congr rfl fun k _ ↦ by simp [velocityMonomial_single]
    have hint_sum := (fin_sum_integral (D := 3) Finset.univ fun k _ ↦
      integrable_quantumMaxwellian_mul_velocityMonomial hz₀_pos
        (by norm_num : (0 : ℝ) < 2 / 3) hθz₀ 0 (Pi.single k 2)).2
    rw [hsum, hint_sum]
    have hterm : ∀ k : Fin 3, (∫ v : EuclideanSpace ℝ (Fin 3),
        quantumMaxwellian z₀ 0 (2 / 3) 0 v * velocityMonomial (Pi.single k 2) v) = 200 / 3 := by
      intro k
      have hk := maxwellianMonomialMoment_zero_theta (D := 3) (ρ := 100) (T := 2 / 3)
        (α := Pi.single k 2) (by norm_num) (by norm_num) (fun d ↦ by
          by_cases hd : d = k <;> [subst hd; skip] <;> simp [*, Pi.single_eq_of_ne])
      have hs2 : (∑ d : Fin 3, Pi.single k 2 d) = 2 := by
        rw [sum_eq_single k (fun d _ hdk ↦ Pi.single_eq_of_ne hdk _)
          (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same]
      rw [maxwellianMonomialMoment_def, multiHalfGamma_single_two, hs2] at hk
      norm_num at hk
      rw [show (-(3 / 2 : ℝ)) = -(3 : ℝ) / 2 by ring] at hk
      dsimp [z₀]
      simp only [velocityMonomial_single]
      rw [hk, show (5 / 2 : ℝ) = 1 + (3 / 2 : ℝ) by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
      calc (1 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ) *
            ((4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (3 / 2 : ℝ)) *
            (100 * (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2))
          = (200 / 3) * ((2 * Real.pi * (2 / 3)) ^ ((3 : ℝ) / 2) *
              (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2)) := by
            have hmul_pow : (2 * Real.pi * (2 / 3 : ℝ)) ^ ((3 : ℝ) / 2) =
                Real.pi ^ (3 / 2 : ℝ) * (4 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show 2 * Real.pi * (2 / 3 : ℝ) = Real.pi * (4 / 3) by ring,
                show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by rfl,
                Real.mul_rpow Real.pi_pos.le (by positivity)]
            rw [hmul_pow]; ring
        _ = 200 / 3 := by rw [hpi_cancel, mul_one]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hmom : MatchesCondensateMoments m₀ u T (-1) f := by
    have hmatch := (boseCondensateMeasure_moments_iff (by omega) (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0) hT_pos hm₀_pos.le u).mpr ⟨rfl, rfl⟩
    rw [matchesCondensateMoments_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_const, smul_eq_mul, mul_one] at hmatch; rw [hmatch.1, hf_mass]
    · rw [integral_id_boseCondensateMeasure (by omega) hm₀_pos.le hT_pos (by norm_num) u,
        smul_zero, hf_mom]
    · rw [hmatch.2, hf_en]; norm_num
  have hφ_bound : ∀ v : EuclideanSpace ℝ (Fin 3),
      |quantumEntropyVarphi (-1) f v| ≤ |Real.log (z₀ / (1 + z₀))| + (3 / 4 : ℝ) * ‖v‖ ^ 2 := by
    intro v
    have hden_v : 0 < 1 - (-1 : ℝ) * f v := by linarith [hf_pos v]
    have hφ_neg : quantumEntropyVarphi (-1) f v < 0 := by
      rw [quantumEntropyVarphi_apply]
      exact Real.log_neg (div_pos (hf_pos v) hden_v) ((div_lt_one hden_v).mpr (by linarith))
    have hfv_eq : f v = z₀ * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) := by
      rw [hf_eq, quantumMaxwellian_def, sub_zero, add_zero, mul_inv, inv_inv, ← Real.exp_neg]
      congr 2; ring
    have hexp_le : Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hratio_ge : z₀ / (1 + z₀) * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) ≤
        f v / (1 - (-1 : ℝ) * f v) := by
      rw [hfv_eq, show 1 - (-1 : ℝ) * (z₀ * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2))) =
          1 + z₀ * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) by ring,
        show z₀ / (1 + z₀) * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) =
          z₀ * Real.exp (-((3 / 4 : ℝ) * ‖v‖ ^ 2)) / (1 + z₀) by ring]
      exact div_le_div_of_nonneg_left (by positivity)
        (add_pos_of_pos_of_nonneg zero_lt_one (by positivity))
        (by linarith [mul_le_of_le_one_right hz₀_pos.le hexp_le])
    have hlog_ge : Real.log (z₀ / (1 + z₀)) - (3 / 4 : ℝ) * ‖v‖ ^ 2 ≤
        quantumEntropyVarphi (-1) f v := by
      rw [quantumEntropyVarphi_apply]
      have h := Real.log_le_log (by positivity) hratio_ge
      rwa [Real.log_mul (div_pos hz₀_pos (by linarith)).ne' (Real.exp_ne_zero _),
        Real.log_exp, ← sub_eq_add_neg] at h
    rw [abs_of_neg hφ_neg]; linarith [neg_abs_le (Real.log (z₀ / (1 + z₀)))]
  have hφ_meas : Measurable (quantumEntropyVarphi (-1) f) := by
    have hfc : Continuous f := by
      rw [hf_eq]; exact continuous_quantumMaxwellian hz₀_pos (by norm_num) hθz₀ 0
    have hden_pos : ∀ v, 0 < 1 - (-1 : ℝ) * f v := fun v ↦ by linarith [hf_pos v]
    exact (Continuous.log (hfc.div (continuous_const.sub (continuous_const.mul hfc))
      fun v ↦ (hden_pos v).ne')
      fun v ↦ (div_pos (hf_pos v) (hden_pos v)).ne').measurable
  have hmul_phi : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      (∀ v, 0 ≤ g v) → Measurable g → Integrable g volume →
      Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) volume →
      Integrable (fun v ↦ g v * quantumEntropyVarphi (-1) f v) volume := by
    intro g hg_nn hg_m hg_i hg2_i
    refine ((hg_i.const_mul |Real.log (z₀ / (1 + z₀))|).add
      (hg2_i.const_mul (3 / 4 : ℝ))).mono' ((hg_m.mul hφ_meas).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Pi.add_apply, u]; rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn v)]
    calc g v * |quantumEntropyVarphi (-1) f v|
        ≤ g v * (|Real.log (z₀ / (1 + z₀))| + (3 / 4 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hφ_bound v) (hg_nn v)
      _ = |Real.log (z₀ / (1 + z₀))| * g v + (3 / 4 : ℝ) * (‖v‖ ^ 2 * g v) := by ring
  have hφMi : Integrable (fun v ↦ quantumEntropyVarphi (-1) f v *
      criticalBoseMaxwellian u T (-1) v) volume := by
    simpa [mul_comm] using hmul_phi (criticalBoseMaxwellian u T (-1))
      (criticalBoseMaxwellian_nonneg hT_pos (by norm_num) u)
      (measurable_criticalBoseMaxwellian u T (-1))
      (integrable_criticalBoseMaxwellian (by omega) hT_pos (by norm_num) u)
      (integrable_norm_sub_sq_mul_criticalBoseMaxwellian (by omega) hT_pos (by norm_num) u)
  have hφfi : Integrable (fun v ↦ f v * quantumEntropyVarphi (-1) f v) volume :=
    hmul_phi f (fun v ↦ (hf_pos v).le)
      (by rw [hf_eq]; exact (continuous_quantumMaxwellian hz₀_pos (by norm_num) hθz₀ 0).measurable)
      hfi hf2i
  have hle := integral_boseCondensate_entropy_sub_nonpos (by omega) hm₀_pos.le hT_pos
    (by norm_num) hf_pos hmom hfi hf2i hφMi hφfi
  have hne : (∫ v, quantumEntropyVarphi (-1) f v ∂boseCondensateMeasure m₀ u T (-1)) -
      (∫ v, f v * quantumEntropyVarphi (-1) f v) ≠ 0 := fun h0 ↦
    hm₀_pos.ne' ((integral_boseCondensate_entropy_sub_eq_zero_iff (by omega) hm₀_pos.le hT_pos
      (by norm_num) hf_pos hmom hfi hf2i hφMi hφfi).mp h0).1
  exact ⟨hT_pos, hm₀_pos, hf_pos, hmom, hfi, hfvi, hf2i, hφMi, hφfi, lt_of_le_of_ne hle hne⟩

end ConservationAndHTheorem

end Papers.arxiv_2312_16585
