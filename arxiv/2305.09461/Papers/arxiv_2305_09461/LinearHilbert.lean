module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09461.ProductIntegralSharp

import PaperLib.Analysis.SpecialFunctions.RieszMellin
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Sharp constants for the linear Hilbert operator on higher-dimensional product spaces

This module formalizes Section 4 (Definition 5 and Theorem 2) of Xiang Li,
Zunwei Fu, and Zhongci Hang (*Sharp constants for a class of linear integral operators on
higher-dimensional product spaces*, `arXiv:2305.09461`).

## Main declarations

* `hilbertKernel`: the single-factor Hilbert-type kernel
  `K_d(x, y) = (‖x‖^d + ‖y‖^d)⁻¹` on `ℝ^d × ℝ^d`, together with nonnegativity, continuity away
  from `(0, 0)`, homogeneity of degree `-d`, and `O(d)` / `SO(d)` invariance.
* `hilbertOp` (`T^*_m`, Definition 5, eq. `(395)`): the multi-factor linear Hilbert operator
  `(T^*_m f) x = ∫_{∏ᵢ ℝ^{nᵢ}} (∏ᵢ (‖x_i‖^{n_i} + ‖y_i‖^{n_i})⁻¹) f(y) dy` on `ProdSpace n`.
* `hilbertSharpConst` (`A`, eq. `(409)` corrected): the exact `L^p → L^p` sharp constant
  `(∏ᵢ (2 π^{nᵢ / 2} / (Γ(nᵢ / 2) nᵢ))) * (Γ(1 - 1 / p) Γ(1 / p))^m` for `1 < p < ∞`.
* `eLpNorm_hilbertOp_le` and `hilbertOp_sharp_norm` (Theorem 2, `thm:main_111`, eqs. `(401)` and
  `(405)`): the sharp `L^p(∏ᵢ ℝ^{nᵢ}) → L^p(∏ᵢ ℝ^{nᵢ})` bound and exact operator norm identity
  `‖T^*_m‖_{L^p → L^p} = hilbertSharpConst n p`.

## Source correspondence

* Section 4, Definition 5 (eq. `(395)`): `hilbertKernel`, `hilbertOp`.
* Section 4, Theorem 2 (`thm:main_111`, eqs. `(401)`, `(405)`, `(409)`):
  `hilbertSharpConst`, `eLpNorm_hilbertOp_le`, `hilbertOp_sharp_norm`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2305_09461

section HilbertKernelAndOperator

/-- Single-factor Hilbert-type kernel `K_d(x, y) = (‖x‖^d + ‖y‖^d)⁻¹` on `ℝ^d × ℝ^d`
(Definition 5, eq. `(395)`). -/
def hilbertKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ ^ d + ‖y‖ ^ d)⁻¹

/-- Unfolding lemma for `hilbertKernel`. -/
theorem hilbertKernel_def (d : ℕ) :
    hilbertKernel d =
      fun (x y : EuclideanSpace ℝ (Fin d)) => (‖x‖ ^ d + ‖y‖ ^ d)⁻¹ :=
  rfl

/-- Pointwise evaluation of `hilbertKernel`. -/
@[simp]
theorem hilbertKernel_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    hilbertKernel d x y = (‖x‖ ^ d + ‖y‖ ^ d)⁻¹ :=
  rfl

theorem hilbertKernel_nonneg (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hilbertKernel d x y := by
  rw [hilbertKernel_apply]
  positivity

theorem hilbertKernel_denom_pos {d : ℕ} (hd : 1 ≤ d)
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hq : q ≠ 0) :
    0 < ‖q.1‖ ^ d + ‖q.2‖ ^ d := by
  have hne0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have hdisj : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (Prod.ext hall.1 hall.2)
  rcases hdisj with hx | hy
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) d) (pow_nonneg (norm_nonneg _) d)
  · exact add_pos_of_nonneg_of_pos (pow_nonneg (norm_nonneg _) d) (pow_pos (norm_pos_iff.mpr hy) d)

theorem hilbertKernel_continuousOn {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (Function.uncurry (hilbertKernel d)) {q | q ≠ 0} := by
  refine ContinuousOn.inv₀ ?_ fun q hq => (hilbertKernel_denom_pos hd hq).ne'
  exact ((continuous_norm.comp continuous_fst).pow d |>.add
    ((continuous_norm.comp continuous_snd).pow d)).continuousOn

theorem hilbertKernel_homog (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    hilbertKernel d (δ • x) (δ • y) = δ ^ (-(d : ℝ)) * hilbertKernel d x y := by
  rw [hilbertKernel_apply, hilbertKernel_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg hδ.le, mul_pow, mul_pow, ← mul_add, mul_inv,
    Real.rpow_neg hδ.le, Real.rpow_natCast]

theorem hilbertKernel_orth (d : ℕ) (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    hilbertKernel d (orthLinearIsometryEquiv R x) (orthLinearIsometryEquiv R y) =
      hilbertKernel d x y := by
  simp only [hilbertKernel_apply, LinearIsometryEquiv.norm_map]

theorem hilbertKernel_so (d : ℕ) (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    hilbertKernel d (specialOrthLinearIsometryEquiv R x) (specialOrthLinearIsometryEquiv R y) =
      hilbertKernel d x y := by
  simp only [hilbertKernel_apply, LinearIsometryEquiv.norm_map]

/-- **Linear Hilbert operator `T^*_m` on higher-dimensional product spaces** (Definition 5,
eq. `(395)`):
`(T^*_m f) x = ∫_{∏ᵢ ℝ^{nᵢ}} (∏ᵢ (‖x_i‖^{n_i} + ‖y_i‖^{n_i})⁻¹) f(y) dy`. -/
def hilbertOp {m : ℕ} (n : Fin m → ℕ) (f : ProdSpace n → ℝ) (x : ProdSpace n) : ℝ :=
  productIntegralOp (fun i => hilbertKernel (n i)) f x

/-- Unfolding lemma for `hilbertOp`. -/
theorem hilbertOp_def {m : ℕ} (n : Fin m → ℕ) (f : ProdSpace n → ℝ) :
    hilbertOp n f = productIntegralOp (fun i => hilbertKernel (n i)) f :=
  rfl

/-- Pointwise evaluation of `hilbertOp`. -/
@[simp]
theorem hilbertOp_apply {m : ℕ} (n : Fin m → ℕ) (f : ProdSpace n → ℝ) (x : ProdSpace n) :
    hilbertOp n f x =
      ∫ y : ProdSpace n,
        (∏ i : Fin m, (‖x i‖ ^ n i + ‖y i‖ ^ n i)⁻¹) * f y ∂prodVolume n :=
  rfl

/-- **Sharp `L^p → L^p` constant for the multi-factor linear Hilbert operator `T^*_m`**
(Theorem 2, `thm:main_111`, eq. `(409)` corrected):
`A = (∏ᵢ (2 π^{nᵢ / 2} / (Γ(nᵢ / 2) nᵢ))) * (Γ(1 - 1 / p) Γ(1 / p))^m`. -/
def hilbertSharpConst {m : ℕ} (n : Fin m → ℕ) (p : ℝ) : ℝ :=
  (∏ i : Fin m, (2 * Real.pi ^ ((n i : ℝ) / 2)) / (Real.Gamma ((n i : ℝ) / 2) * (n i : ℝ))) *
    (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) ^ m

/-- Unfolding lemma for `hilbertSharpConst`. -/
theorem hilbertSharpConst_def {m : ℕ} (n : Fin m → ℕ) (p : ℝ) :
    hilbertSharpConst n p =
      (∏ i : Fin m, (2 * Real.pi ^ ((n i : ℝ) / 2)) / (Real.Gamma ((n i : ℝ) / 2) * (n i : ℝ))) *
        (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) ^ m :=
  rfl

theorem hilbertSharpConst_nonneg {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    {p : ℝ} (hp1 : 1 < p) :
    0 ≤ hilbertSharpConst n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have h1mp : 0 < 1 - 1 / p := sub_pos.mpr (div_lt_one hp0 |>.mpr hp1)
  rw [hilbertSharpConst_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (pow_nonneg (mul_nonneg
    (Real.Gamma_pos_of_pos h1mp).le (Real.Gamma_pos_of_pos h1p).le) m)
  have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
  have hgamma : 0 < Real.Gamma ((n i : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi ^ ((n i : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

end HilbertKernelAndOperator

section RadialBetaEvaluation

private lemma integral_Ioi_rpow_neg_inv_div_one_add {p : ℝ} (hp1 : 1 < p) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / p)) / (1 + s)) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), s ^ (-(1 / p)) / (1 + s)) =
        Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hβ₀ : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
  have hβ₁ : 1 - 1 / p < 1 := sub_lt_self 1 (one_div_pos.mpr hp0)
  have hexp : ∀ s : ℝ, s ^ ((1 - 1 / p) - 1) / (1 + s) = s ^ (-(1 / p)) / (1 + s) := by
    intro s
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hexp] using Real.integrableOn_rpow_div_one_add_Ioi hβ₀ hβ₁
  · have hint := Real.integral_rpow_div_one_add_Ioi hβ₀ hβ₁
    simp only [hexp] at hint
    rw [hint, show Real.pi * (1 - 1 / p) = Real.pi - Real.pi * (1 / p) by ring,
      Real.sin_pi_sub, ← Real.Gamma_mul_Gamma_one_sub (1 / p), mul_comm]

private lemma radial_hilbert_subst_ident {d : ℕ} (hd : 1 ≤ d) {p : ℝ} {r : ℝ} (hr : 0 < r) :
    ((d : ℝ) * r ^ (d - 1)) * ((r ^ d) ^ (-(1 / p)) / (1 + r ^ d)) =
      (d : ℝ) * (r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)) := by
  have hne0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have hr_pow : r ^ (d - 1) = r ^ (d : ℝ) * r ^ (-1 : ℝ) := by
    rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨k, rfl⟩
    rw [Nat.succ_sub_one, Real.rpow_natCast, Real.rpow_neg_one, pow_succ,
      mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  have hrd_rpow : (r ^ d) ^ (-(1 / p)) = r ^ ((d : ℝ) * (-(1 / p))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  rw [hr_pow, hrd_rpow]
  calc (d : ℝ) * (r ^ (d : ℝ) * r ^ (-1 : ℝ)) * (r ^ ((d : ℝ) * (-(1 / p))) / (1 + r ^ d))
      = (d : ℝ) * ((r ^ (d : ℝ) * r ^ ((d : ℝ) * (-(1 / p))) * r ^ (-1 : ℝ)) / (1 + r ^ d)) := by
        ring
    _ = (d : ℝ) * (r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 3
        ring

private lemma radial_hilbert_Ioi_eval {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p) :
    IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)) (Set.Ioi 0) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)) =
        (d : ℝ)⁻¹ * (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) := by
  have hne0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have himg : (fun r : ℝ => r ^ d) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨?_, fun hs => ⟨s ^ ((d : ℝ)⁻¹), Real.rpow_pos_of_pos hs _, ?_⟩⟩
    · rintro ⟨r, hr, rfl⟩
      exact pow_pos hr d
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hinj : Set.InjOn (fun r : ℝ => r ^ d) (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    exact (pow_left_inj₀ (le_of_lt hr₁) (le_of_lt hr₂) hne0).mp h
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ => r ^ d) ((d : ℝ) * r ^ (d - 1)) (Set.Ioi 0) r :=
    fun r _ => (hasDerivAt_pow d r).hasDerivWithinAt
  obtain ⟨hint_s, heval_s⟩ := integral_Ioi_rpow_neg_inv_div_one_add hp1
  have habs_eq : Set.EqOn
      (fun r : ℝ => |(d : ℝ) * r ^ (d - 1)| • ((r ^ d) ^ (-(1 / p)) / (1 + r ^ d)))
      (fun r : ℝ => (d : ℝ) * (r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)))
      (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    exact radial_hilbert_subst_ident hd hr
  have hint_mul : IntegrableOn
      (fun r : ℝ => (d : ℝ) * (r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d))) (Set.Ioi 0) := by
    rw [← integrableOn_congr_fun habs_eq measurableSet_Ioi]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun s : ℝ => s ^ (-(1 / p)) / (1 + s))).mp (by rwa [himg])
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, inv_mul_cancel_left₀ hd_pos.ne'] using hint_mul.const_mul (d : ℝ)⁻¹
  · have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun s : ℝ => s ^ (-(1 / p)) / (1 + s))
    rw [himg, heval_s, setIntegral_congr_fun measurableSet_Ioi habs_eq,
      integral_const_mul] at hcov
    exact (eq_inv_mul_iff_mul_eq₀ hd_pos.ne').mpr hcov.symm

private lemma single_factor_hilbert_integral {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp1 : 1 < p) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        hilbertKernel d (unitBasisZero hd).1 y * ‖y‖ ^ (-(d : ℝ) / p)) ∧
      (∫ y : EuclideanSpace ℝ (Fin d),
        hilbertKernel d (unitBasisZero hd).1 y * ‖y‖ ^ (-(d : ℝ) / p)) =
        (2 * Real.pi ^ ((d : ℝ) / 2)) / (Real.Gamma ((d : ℝ) / 2) * (d : ℝ)) *
          (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    hilbertKernel d (unitBasisZero hd).1 y * ‖y‖ ^ (-(d : ℝ) / p)
  have hg_nn : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (hilbertKernel_nonneg d _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hg_meas : Measurable g :=
    ((measurable_of_continuousOn_compl_zero (hilbertKernel_continuousOn hd)).comp
      (measurable_const.prodMk measurable_id)).mul (continuous_norm.measurable.pow_const _)
  let rad : ℝ → ℝ := fun r => r ^ ((d : ℝ) * (1 - 1 / p)) / (1 + r ^ d)
  have hrad_nn : ∀ r : PosReal, 0 ≤ rad r := fun r => by
    have hr_pos : 0 < (r : ℝ) := r.2
    exact div_nonneg (Real.rpow_nonneg hr_pos.le _) (by positivity)
  have hrad_meas : Measurable (fun r : PosReal => rad r) :=
    ((measurable_subtype_coe.pow_const _).div
      (measurable_const.add (measurable_subtype_coe.pow_const d)))
  have hrad_inv_eqOn : Set.EqOn (fun r : ℝ => r⁻¹ • rad r)
      (fun r : ℝ => r ^ ((d : ℝ) * (1 - 1 / p) - 1) / (1 + r ^ d)) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only [rad]
    rw [smul_eq_mul, inv_mul_eq_div, div_right_comm, Real.rpow_sub_one hr.ne']
  obtain ⟨hrad_Ioi_int, hrad_Ioi_eval⟩ := radial_hilbert_Ioi_eval hd hp1
  have hrad_pos_int : Integrable (fun r : PosReal => rad r) multHaarPos := by
    rw [integrable_multHaarPos_iff, integrableOn_congr_fun hrad_inv_eqOn measurableSet_Ioi]
    exact hrad_Ioi_int
  have hrad_pos_eval : (∫ r : PosReal, rad r ∂multHaarPos) =
      (d : ℝ)⁻¹ * (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) := by
    rw [integral_multHaarPos_eq, setIntegral_congr_fun measurableSet_Ioi hrad_inv_eqOn,
      hrad_Ioi_eval]
  have hrad_lint_eq : (∫⁻ r : PosReal, ENNReal.ofReal (rad r) ∂multHaarPos) =
      ENNReal.ofReal ((d : ℝ)⁻¹ * (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p))) := by
    rw [← hrad_pos_eval,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hrad_nn) hrad_meas.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hrad_meas.aestronglyMeasurable
      (ae_of_all _ hrad_nn)).mpr hrad_pos_int
  have hpolar := lintegral_prodVolume_eq_multHaarPi_prodSphere (fun _ : Fin 1 => hd)
    (hg_meas.comp (measurable_pi_apply 0)).ennreal_ofReal
  have he1_norm : ‖(unitBasisZero hd).1‖ = 1 := norm_eq_of_mem_sphere _
  have hsphere_univ : prodSphereMeasure (fun _ : Fin 1 => d) univ =
      ENNReal.ofReal (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
    rw [prodSphereMeasure_def, Measure.pi_univ, Fin.prod_univ_one,
      ← toSphere_real_univ_euclidean hd, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ univ)]
  have h_inner_t : ∀ t : Fin 1 → PosReal,
      (∫⁻ u : ProdSphere (fun _ : Fin 1 => d),
        ENNReal.ofReal (g (radialSphereScale t u 0)) ∂prodSphereMeasure (fun _ : Fin 1 => d)) =
        ENNReal.ofReal ((1 + (t 0 : ℝ) ^ d)⁻¹ * (t 0 : ℝ) ^ (-(d : ℝ) / p)) *
          prodSphereMeasure (fun _ : Fin 1 => d) univ := by
    intro t
    have hconst_u : ∀ u : ProdSphere (fun _ : Fin 1 => d),
        g (radialSphereScale t u 0) = (1 + (t 0 : ℝ) ^ d)⁻¹ * (t 0 : ℝ) ^ (-(d : ℝ) / p) := by
      intro u
      have ht_pos : 0 < (t 0 : ℝ) := (t 0).2
      simp only [g, hilbertKernel_apply, radialSphereScale_apply, he1_norm,
        one_pow, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht_pos.le]
    simp_rw [hconst_u]
    rw [lintegral_const]
  dsimp only [Function.comp_apply] at hpolar
  simp_rw [h_inner_t, ← mul_assoc] at hpolar
  rw [lintegral_mul_const _
    (f := fun t : Fin 1 → PosReal =>
      ENNReal.ofReal (∏ i : Fin 1, (t i : ℝ) ^ d) *
        ENNReal.ofReal ((1 + (t 0 : ℝ) ^ d)⁻¹ * (t 0 : ℝ) ^ (-(d : ℝ) / p)))
    ((Finset.measurable_prod _ fun i _ =>
        (measurable_subtype_coe.comp (measurable_pi_apply i)).pow_const d).ennreal_ofReal.mul
      ((measurable_const.add
        ((measurable_subtype_coe.comp (measurable_pi_apply 0)).pow_const d)).inv.mul
        ((measurable_subtype_coe.comp (measurable_pi_apply 0)).pow_const _)).ennreal_ofReal)]
    at hpolar
  let e1 : (Fin 1 → PosReal) ≃ᵐ PosReal := MeasurableEquiv.funUnique (Fin 1) PosReal
  have hmp1 : MeasurePreserving e1 (multHaarPi 1) multHaarPos := by
    rw [multHaarPi_def]
    exact measurePreserving_funUnique multHaarPos (Fin 1)
  have h_outer_eq :
      (∫⁻ t : Fin 1 → PosReal,
        ENNReal.ofReal (∏ i : Fin 1, (t i : ℝ) ^ d) *
          ENNReal.ofReal ((1 + (t 0 : ℝ) ^ d)⁻¹ * (t 0 : ℝ) ^ (-(d : ℝ) / p))
        ∂multHaarPi 1) =
      ENNReal.ofReal ((d : ℝ)⁻¹ * (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p))) := by
    rw [← hmp1.symm.lintegral_comp_emb e1.symm.measurableEmbedding, ← hrad_lint_eq]
    refine lintegral_congr fun r => ?_
    have hr_pos : 0 < (r : ℝ) := r.2
    have hsymm0 : e1.symm r 0 = r := rfl
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (e1.symm r i).2.le _)]
    congr 1
    simp only [Fin.prod_univ_one, hsymm0, rad]
    have hpow_comb :
        (r : ℝ) ^ d * (r : ℝ) ^ (-(d : ℝ) / p) = (r : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos]
      congr 1
      ring
    calc (r : ℝ) ^ d * ((1 + (r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (-(d : ℝ) * p⁻¹))
        = ((r : ℝ) ^ d * (r : ℝ) ^ (-(d : ℝ) / p)) * (1 + (r : ℝ) ^ d)⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ = (r : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) / (1 + (r : ℝ) ^ d) := by
          rw [hpow_comb, ← div_eq_mul_inv]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have h1mp : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
  have hgamma_d : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_d : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgamma1 : 0 < Real.Gamma (1 - 1 / p) := Real.Gamma_pos_of_pos h1mp
  have hgamma2 : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos h1p
  rw [h_outer_eq, hsphere_univ, ← ENNReal.ofReal_mul (by positivity)] at hpolar
  let e_space : ProdSpace (fun _ : Fin 1 => d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))
  have hmp_space : MeasurePreserving e_space (prodVolume (fun _ : Fin 1 => d)) volume := by
    rw [prodVolume_def]
    exact measurePreserving_funUnique (volume : Measure (EuclideanSpace ℝ (Fin d))) (Fin 1)
  have hg_lint : (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g y) ∂volume) =
      ENNReal.ofReal ((2 * Real.pi ^ ((d : ℝ) / 2)) / (Real.Gamma ((d : ℝ) / 2) * (d : ℝ)) *
        (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p))) := by
    rw [← hmp_space.lintegral_comp_emb e_space.measurableEmbedding]
    change ∫⁻ y : ProdSpace (fun _ : Fin 1 => d), ENNReal.ofReal (g (y 0)) ∂prodVolume _ = _
    rw [hpolar]
    congr 1
    ring
  have hg_int : Integrable g :=
    (lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_nn)).mp (hg_lint ▸ ENNReal.ofReal_ne_top)
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable,
    hg_lint, ENNReal.toReal_ofReal]
  positivity

private lemma lintegral_prodVolume_prod {m : ℕ} {n : Fin m → ℕ}
    {f : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ y : ProdSpace n, ∏ i : Fin m, f i (y i) ∂prodVolume n) =
      ∏ i : Fin m, ∫⁻ y_i : EuclideanSpace ℝ (Fin (n i)), f i y_i ∂volume := by
  induction m with
  | zero =>
    rw [lintegral_unique]
    simp [prodVolume_def]
  | succ k ih =>
    let n' : Fin k → ℕ := fun i => n i.succ
    let e_space : ProdSpace n ≃ᵐ EuclideanSpace ℝ (Fin (n 0)) × ProdSpace n' :=
      MeasurableEquiv.piFinSuccAbove (fun i => EuclideanSpace ℝ (Fin (n i))) 0
    have hmp : MeasurePreserving e_space (prodVolume n) (volume.prod (prodVolume n')) :=
      measurePreserving_piFinSuccAbove
        (fun i => (volume : Measure (EuclideanSpace ℝ (Fin (n i))))) 0
    rw [← hmp.symm.lintegral_comp_emb e_space.symm.measurableEmbedding]
    have hm_pair : Measurable fun a : EuclideanSpace ℝ (Fin (n 0)) × ProdSpace n' =>
        ∏ i : Fin (k + 1), f i (e_space.symm a i) :=
      Finset.measurable_prod _ fun i _ =>
        (hf i).comp ((measurable_pi_apply i).comp e_space.symm.measurable)
    rw [lintegral_prod _ hm_pair.aemeasurable]
    have h_inner : ∀ y0 : EuclideanSpace ℝ (Fin (n 0)),
        (∫⁻ y' : ProdSpace n', ∏ i : Fin (k + 1), f i (e_space.symm (y0, y') i)
          ∂prodVolume n') =
          f 0 y0 * ∏ i : Fin k, ∫⁻ y_i : EuclideanSpace ℝ (Fin (n' i)),
            f i.succ y_i ∂volume := by
      intro y0
      have hsplit : (fun y' : ProdSpace n' =>
          ∏ i : Fin (k + 1), f i (e_space.symm (y0, y') i)) =
          fun y' : ProdSpace n' =>
            f 0 y0 * ∏ i : Fin k, f i.succ (y' i) := by
        ext y'
        rw [Fin.prod_univ_succ]
        rfl
      rw [hsplit, lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        (hf i.succ).comp (measurable_pi_apply i)), ih (fun i => hf i.succ)]
    simp_rw [h_inner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- Evaluates the multi-factor Stein–Weiss constant `productSteinWeissConst` for the Hilbert-type
kernel `fun i => hilbertKernel (n i)` and establishes integrability of the weighted kernel on
`ProdSpace n`. -/
theorem integrable_hilbertWeight_and_const_eq {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p) :
    Integrable (fun y : ProdSpace n =>
        (∏ i : Fin m, hilbertKernel (n i) (unitBasisZero (hn i)).1 (y i)) *
          (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n) ∧
      productSteinWeissConst hn p (fun i => hilbertKernel (n i)) = hilbertSharpConst n p := by
  let g : ProdSpace n → ℝ := fun y =>
    (∏ i : Fin m, hilbertKernel (n i) (unitBasisZero (hn i)).1 (y i)) *
      (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))
  let g_i : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → ℝ := fun i y_i =>
    hilbertKernel (n i) (unitBasisZero (hn i)).1 y_i * ‖y_i‖ ^ (-(n i : ℝ) / p)
  have hg_prod : ∀ y : ProdSpace n, g y = ∏ i : Fin m, g_i i (y i) := fun y =>
    Finset.prod_mul_distrib.symm
  have hg_nn : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hilbertKernel_nonneg (n i) _ _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hgi_nn : ∀ i y_i, 0 ≤ g_i i y_i := fun i y_i =>
    mul_nonneg (hilbertKernel_nonneg (n i) _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgi_meas : ∀ i, Measurable (g_i i) := fun i =>
    ((measurable_of_continuousOn_compl_zero (hilbertKernel_continuousOn (hn i))).comp
      (measurable_const.prodMk measurable_id)).mul (continuous_norm.measurable.pow_const _)
  have hg_meas : Measurable g := by
    have : g = fun y => ∏ i : Fin m, g_i i (y i) := funext hg_prod
    rw [this]
    exact Finset.measurable_prod _ fun i _ => (hgi_meas i).comp (measurable_pi_apply i)
  have hgi_lint : ∀ i,
      (∫⁻ y_i : EuclideanSpace ℝ (Fin (n i)), ENNReal.ofReal (g_i i y_i) ∂volume) =
        ENNReal.ofReal ((2 * Real.pi ^ ((n i : ℝ) / 2)) /
            (Real.Gamma ((n i : ℝ) / 2) * (n i : ℝ)) *
          (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p))) := by
    intro i
    obtain ⟨hint_i, heval_i⟩ := single_factor_hilbert_integral (hn i) hp1
    rw [← heval_i,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hgi_nn i)) (hgi_meas i).aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable (hgi_meas i).aestronglyMeasurable
      (ae_of_all _ (hgi_nn i))).mpr hint_i
  have hg_lint : (∫⁻ y : ProdSpace n, ENNReal.ofReal (g y) ∂prodVolume n) =
      ENNReal.ofReal (hilbertSharpConst n p) := by
    have heq_f : (fun y : ProdSpace n => ENNReal.ofReal (g y)) =
        fun y : ProdSpace n => ∏ i : Fin m, ENNReal.ofReal (g_i i (y i)) := by
      ext y
      rw [hg_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ => hgi_nn i (y i))]
    rw [heq_f, lintegral_prodVolume_prod (fun i => (hgi_meas i).ennreal_ofReal)]
    simp_rw [hgi_lint]
    rw [hilbertSharpConst_def, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      have hp0 : 0 < p := zero_lt_one.trans hp1
      have h1p : 0 < 1 / p := one_div_pos.mpr hp0
      have h1mp : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
      have hni : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (hn i)
      have hgamma_n : 0 < Real.Gamma ((n i : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hpi_n : 0 < Real.pi ^ ((n i : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
      have hgamma1 : 0 < Real.Gamma (1 - 1 / p) := Real.Gamma_pos_of_pos h1mp
      have hgamma2 : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos h1p
      positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hg_int : Integrable g (prodVolume n) :=
    (lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_nn)).mp (hg_lint ▸ ENNReal.ofReal_ne_top)
  refine ⟨hg_int, ?_⟩
  rw [productSteinWeissConst_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable,
    hg_lint, ENNReal.toReal_ofReal (hilbertSharpConst_nonneg hn hp1)]

end RadialBetaEvaluation

section LinearHilbertMainTheorem

/-- **Theorem 2 (`thm:main_111`, eq. `(401)`), `L^p → L^p` bound for the linear Hilbert operator**:
for `1 < p < ∞`, `m ∈ ℕ`, and `n_i ≥ 1`,
`‖T^*_m f‖_{L^p(∏ᵢ ℝ^{nᵢ})} ≤ hilbertSharpConst n p * ‖f‖_{L^p(∏ᵢ ℝ^{nᵢ})}`. -/
theorem eLpNorm_hilbertOp_le {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    {p : ℝ} (hp1 : 1 < p) {f : ProdSpace n → ℝ}
    (hf : AEStronglyMeasurable f (prodVolume n)) :
    eLpNorm (hilbertOp n f) (ENNReal.ofReal p) (prodVolume n) ≤
      ENNReal.ofReal (hilbertSharpConst n p) *
        eLpNorm f (ENNReal.ofReal p) (prodVolume n) := by
  obtain ⟨hC_int, hC_eq⟩ := integrable_hilbertWeight_and_const_eq hn hp1
  rw [hilbertOp_def, ← hC_eq]
  exact eLpNorm_productIntegralOp_le hn hp1
    (fun i x y => hilbertKernel_nonneg (n i) x y)
    (fun i => hilbertKernel_continuousOn (hn i))
    (fun i _ hδ x y => hilbertKernel_homog (n i) hδ x y)
    (fun i => sphericalSliceSymmetric_of_orthogonalGroup (hn i)
      (fun x y => hilbertKernel_nonneg (n i) x y)
      (measurable_of_continuousOn_compl_zero (hilbertKernel_continuousOn (hn i)))
      (fun R x y => hilbertKernel_orth (n i) R x y))
    hC_int hf

/-- **Theorem 2 (`thm:main_111`, eq. `(405)`), sharp `L^p → L^p` operator norm for the linear
Hilbert operator**: for `1 < p < ∞`, `m ∈ ℕ`, and `n_i ≥ 1`,
`‖T^*_m‖_{L^p(∏ᵢ ℝ^{nᵢ}) → L^p(∏ᵢ ℝ^{nᵢ})} = hilbertSharpConst n p`. -/
theorem hilbertOp_sharp_norm {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    {p : ℝ} (hp1 : 1 < p) :
    (⨆ (f : ProdSpace n → ℝ) (_ : AEStronglyMeasurable f (prodVolume n))
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal p) (prodVolume n) ≠ ∞),
      eLpNorm (hilbertOp n f) (ENNReal.ofReal p) (prodVolume n) /
        eLpNorm f (ENNReal.ofReal p) (prodVolume n)) =
    ENNReal.ofReal (hilbertSharpConst n p) := by
  obtain ⟨hC_int, hC_eq⟩ := integrable_hilbertWeight_and_const_eq hn hp1
  simp_rw [hilbertOp_def]
  rw [← hC_eq]
  exact productIntegralOp_sharp_norm_of_orthogonalGroup hn hp1
    (fun i x y => hilbertKernel_nonneg (n i) x y)
    (fun i => hilbertKernel_continuousOn (hn i))
    (fun i _ hδ x y => hilbertKernel_homog (n i) hδ x y)
    (fun i R x y => hilbertKernel_orth (n i) R x y)
    hC_int

/-- Concrete intended-domain non-vacuity check on `ℝ² × ℝ³` (`m = 2`, `n = ![2, 3]`, `p = 2`):
the sharp `L^2(ℝ² × ℝ³) → L^2(ℝ² × ℝ³)` operator norm of `hilbertOp ![2, 3]` equals `4 π⁴ / 3`. -/
theorem hilbertOp_sharp_norm_example_R2_R3 :
    (⨆ (f : ProdSpace ![2, 3] → ℝ) (_ : AEStronglyMeasurable f (prodVolume ![2, 3]))
      (_ : eLpNorm f (ENNReal.ofReal 2) (prodVolume ![2, 3]) ≠ 0)
      (_ : eLpNorm f (ENNReal.ofReal 2) (prodVolume ![2, 3]) ≠ ∞),
      eLpNorm (hilbertOp ![2, 3] f) (ENNReal.ofReal 2) (prodVolume ![2, 3]) /
        eLpNorm f (ENNReal.ofReal 2) (prodVolume ![2, 3])) =
    ENNReal.ofReal (4 * Real.pi ^ 4 / 3) := by
  have hn : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> decide
  rw [hilbertOp_sharp_norm hn (by norm_num : (1 : ℝ) < 2)]
  congr 1
  simp only [hilbertSharpConst, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.Gamma_one, Real.rpow_one, h32, Real.Gamma_add_one (by norm_num),
    h12, Real.Gamma_one_half_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi32 : Real.pi ^ (1 / 2 + 1 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.rpow_add hpi, Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [hpi32]
  field_simp [hsqrt_ne]
  nlinarith [hsq]

end LinearHilbertMainTheorem

end Papers.arxiv_2305_09461
