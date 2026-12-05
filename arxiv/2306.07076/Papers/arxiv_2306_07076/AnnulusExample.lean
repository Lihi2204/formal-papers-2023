module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.DiskDatum
public import Papers.arxiv_2306_07076.LowerBounds
public import Papers.arxiv_2306_07076.QuantileCriteria
public import Papers.arxiv_2306_07076.VarianceBounds

/-!
# Compact-Support Variance Cross-Links and Annular Uniform Initial Data

Formalizes the compact-support cross-links `T^*_{c_4} ≤ T^*_{c_3}` and `T^*_{c_5} ≤ T^*_{c_3}`
from Section 2 (`lines 2186–2210`) together with Example 1 (uniform density on an annulus,
`\eqref{hbound}`, `lines 3618–3651`) in Section 4.3 of Patrick Maheux, *"Upper bounds for the
blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"*
(`arXiv:2306.07076`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksUpperBoundFour_le_pksUpperBoundThree`,
  `Papers.arxiv_2306_07076.pksUpperBoundFive_le_pksUpperBoundThree`:
  cross-links comparing $T^*_{c_4}$ and $T^*_{c_5}$ against $T^*_{c_3}(R_0(K), M)$
  (`lines 2186–2210`).
* `Papers.arxiv_2306_07076.pksAnnulusInitial`,
  `Papers.arxiv_2306_07076.pksAnnulusAuxFun`,
  `Papers.arxiv_2306_07076.integral_pksAnnulusInitial`,
  `Papers.arxiv_2306_07076.pksHeatWeight_pksAnnulusInitial_center`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksAnnulusAuxInv`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksAnnulusAuxInv`,
  `Papers.arxiv_2306_07076.pksVirialBarycenter_pksAnnulusInitial`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_pksAnnulusInitial`,
  `Papers.arxiv_2306_07076.pksAnnulusInitial_uniform_bounds`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksAnnulus_uniform`:
  annular uniform density example (`lines 3618–3651`, `\eqref{hbound}`).

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 2 (`lines 2186–2210`): `pksUpperBoundFour_le_pksUpperBoundThree`,
    `pksUpperBoundFive_le_pksUpperBoundThree`.
  * Section 4.3 Example 1 (`lines 3618–3651`, `\eqref{hbound}`): `pksAnnulusInitial`,
    `pksAnnulusAuxFun`, `pksCriticalTime_le_pksAnnulusAuxInv`,
    `maximalExistenceTime_le_pksAnnulusAuxInv`, `pksBetaVariance_two_pksAnnulusInitial`,
    `pksAnnulusInitial_uniform_bounds`, `maximalExistenceTime_le_pksAnnulus_uniform`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. Compact-Support Cross-Links Between Variance and Circumradius Bounds -/

section CrossLinks

private lemma nonempty_of_ae_support_and_mass {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hM : 8 * π < ∫ x, n₀ x)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) : K.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hae : n₀ =ᵐ[volume] 0 := hsupp.mono fun x hx ↦ hx (by simp [hne])
  have hint0 : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x = 0 := by
    rw [integral_congr_ae hae]; simp
  linarith [pi_pos]

/-- **Cross-link `T^*_{c_4}(n₀) ≤ T^*_{c_3}(R_0(K), M)`:**
for any integrable, a.e. nonnegative initial datum of supercritical mass `M > 8π` supported a.e.
in a bounded set `K`, the $2$-variance bound is at most the minimal-enclosing-disk bound. -/
theorem pksUpperBoundFour_le_pksUpperBoundThree {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_bdd : Bornology.IsBounded K)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    pksUpperBoundFour n₀ ≤ pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x) := by
  have hK_ne := nonempty_of_ae_support_and_mass hM hsupp
  have hsub := subset_closedBall_circumcenter_minEnclosingRadius hK_ne hK_bdd
  have hsupp_cb : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (Metric.circumcenter hK_ne hK_bdd) (pksMinEnclosingRadius K) →
        n₀ x = 0 := hsupp.mono fun x hx hnot ↦ hx fun hxK ↦ hnot (hsub hxK)
  rw [pksUpperBoundThree_def]
  exact pksUpperBoundFour_le_radius_bound hn₀_int hn₀_nn hM hsupp_cb

/-- **Cross-link `T^*_{c_5}(n₀, β) ≤ T^*_{c_3}(R_0(K), M)`:**
for any integrable, a.e. nonnegative initial datum of supercritical mass `M > 8π` supported a.e.
in a bounded set `K` and any `β > 0`, `pksUpperBoundFive n₀ β ≤ pksUpperBoundThree (R_0(K)) M`. -/
theorem pksUpperBoundFive_le_pksUpperBoundThree {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x, n₀ x) (hK_bdd : Bornology.IsBounded K) {β : ℝ} (hβ : 0 < β)
    (hsupp : ∀ᵐ x ∂volume, x ∉ K → n₀ x = 0) :
    pksUpperBoundFive n₀ β ≤ pksUpperBoundThree (pksMinEnclosingRadius K) (∫ x, n₀ x) := by
  have hK_ne := nonempty_of_ae_support_and_mass hM hsupp
  have hsub := subset_closedBall_circumcenter_minEnclosingRadius hK_ne hK_bdd
  have hsupp_cb : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (Metric.circumcenter hK_ne hK_bdd) (pksMinEnclosingRadius K) →
        n₀ x = 0 := hsupp.mono fun x hx hnot ↦ hx fun hxK ↦ hnot (hsub hxK)
  rw [pksUpperBoundThree_def]
  exact pksUpperBoundFive_le_radius_bound hn₀_int hn₀_nn hM hβ hsupp_cb

end CrossLinks

/-! ### 2. Uniform Annulus Example -/

section AnnulusExample

/-- Annular uniform initial datum
$n_0(x) := \sigma (\mathbf{1}_{B(z_0, R_2)}(x) - \mathbf{1}_{B(z_0, R_1)}(x))$. -/
def pksAnnulusInitial (σ R₁ R₂ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pksDiskInitial σ R₂ z₀ x - pksDiskInitial σ R₁ z₀ x

theorem pksAnnulusInitial_def (σ R₁ R₂ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksAnnulusInitial σ R₁ R₂ z₀ x = pksDiskInitial σ R₂ z₀ x - pksDiskInitial σ R₁ z₀ x := by
  rfl

theorem pksAnnulusInitial_eq_mul_ite (σ R₁ R₂ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2))
    [Decidable (x ∈ Metric.ball z₀ R₂)] [Decidable (x ∈ Metric.ball z₀ R₁)] :
    pksAnnulusInitial σ R₁ R₂ z₀ x =
      σ * ((if x ∈ Metric.ball z₀ R₂ then (1 : ℝ) else 0) -
        if x ∈ Metric.ball z₀ R₁ then (1 : ℝ) else 0) := by
  rw [pksAnnulusInitial_def, pksDiskInitial_eq_ite, pksDiskInitial_eq_ite]
  split_ifs <;> ring

@[simp, grind =]
theorem pksAnnulusInitial_translate (σ R₁ R₂ : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksAnnulusInitial σ R₁ R₂ z₀ (x + z₀) = pksAnnulusInitial σ R₁ R₂ 0 x := by
  rw [pksAnnulusInitial_def, pksAnnulusInitial_def, pksDiskInitial_translate,
    pksDiskInitial_translate]

/-- Pointwise nonnegativity of `pksAnnulusInitial` when `0 ≤ σ` and `R₁ ≤ R₂`. -/
theorem pksAnnulusInitial_nonneg {σ R₁ R₂ : ℝ} (hσ : 0 ≤ σ) (hR : R₁ ≤ R₂)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pksAnnulusInitial σ R₁ R₂ z₀ x := by
  rw [pksAnnulusInitial_def]
  by_cases hx1 : x ∈ Metric.ball z₀ R₁
  · simp [hx1, Metric.ball_subset_ball hR hx1]
  · by_cases hx2 : x ∈ Metric.ball z₀ R₂ <;> simp [hx1, hx2, hσ]

/-- Almost-everywhere nonnegativity of `pksAnnulusInitial` when `0 ≤ σ` and `R₁ ≤ R₂`. -/
theorem pksAnnulusInitial_ae_nonneg {σ R₁ R₂ : ℝ} (hσ : 0 ≤ σ) (hR : R₁ ≤ R₂)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ᵐ[volume] pksAnnulusInitial σ R₁ R₂ z₀ :=
  ae_of_all _ (pksAnnulusInitial_nonneg hσ hR z₀)

/-- `pksAnnulusInitial` belongs to `L^p(ℝ²)` for every exponent `p : ℝ≥0∞`. -/
theorem memLp_pksAnnulusInitial (σ R₁ R₂ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) (p : ℝ≥0∞) :
    MemLp (pksAnnulusInitial σ R₁ R₂ z₀) p volume :=
  (memLp_pksDiskInitial σ R₂ z₀ p).sub (memLp_pksDiskInitial σ R₁ z₀ p)

/-- Integrability of `pksAnnulusInitial σ R₁ R₂ z₀` on `ℝ²`. -/
theorem integrable_pksAnnulusInitial (σ R₁ R₂ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (pksAnnulusInitial σ R₁ R₂ z₀) :=
  (integrable_pksDiskInitial σ R₂ z₀).sub (integrable_pksDiskInitial σ R₁ z₀)

/-- Total mass of an annular initial datum (`0 ≤ R₁`, `0 ≤ R₂`):
`∫ x, pksAnnulusInitial σ R₁ R₂ z₀ x = π * σ * (R₂ ^ 2 - R₁ ^ 2)`. -/
theorem integral_pksAnnulusInitial (σ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x =
      π * σ * (R₂ ^ 2 - R₁ ^ 2) := by
  have heq : pksAnnulusInitial σ R₁ R₂ z₀ =
      fun x ↦ pksDiskInitial σ R₂ z₀ x - pksDiskInitial σ R₁ z₀ x :=
    funext fun x ↦ pksAnnulusInitial_def σ R₁ R₂ z₀ x
  rw [heq, integral_sub (integrable_pksDiskInitial σ R₂ z₀) (integrable_pksDiskInitial σ R₁ z₀),
    integral_pksDiskInitial σ hR₂ z₀, integral_pksDiskInitial σ hR₁ z₀]
  ring

/-- Centered radial symmetry of `pksAnnulusInitial σ R₁ R₂ z₀` around `z₀`. -/
theorem isRadiallySymmetricAt_pksAnnulusInitial (σ R₁ R₂ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt (pksAnnulusInitial σ R₁ R₂ z₀) z₀ := by
  rw [isRadiallySymmetricAt_iff]; intro x y hxy; classical
  rw [pksAnnulusInitial_translate, pksAnnulusInitial_translate, pksAnnulusInitial_def,
    pksAnnulusInitial_def, pksDiskInitial_eq_ite, pksDiskInitial_eq_ite, pksDiskInitial_eq_ite,
    pksDiskInitial_eq_ite, Metric.mem_ball, Metric.mem_ball, Metric.mem_ball, Metric.mem_ball,
    dist_zero_right, dist_zero_right, hxy]

/-- Exact $L^\infty$ norm of `pksAnnulusInitial σ R₁ R₂ z₀` for `0 ≤ σ` and `0 ≤ R₁ < R₂`:
`eLpNormEssSup (pksAnnulusInitial σ R₁ R₂ z₀) volume = ENNReal.ofReal σ`. -/
theorem eLpNormEssSup_pksAnnulusInitial_eq {σ R₁ R₂ : ℝ} (hσ : 0 ≤ σ) (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    eLpNormEssSup (pksAnnulusInitial σ R₁ R₂ z₀) volume = ENNReal.ofReal σ := by
  have hle : eLpNormEssSup (pksAnnulusInitial σ R₁ R₂ z₀) volume ≤ ENNReal.ofReal σ := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    have hpt : pksAnnulusInitial σ R₁ R₂ z₀ x ≤ σ := by
      rw [pksAnnulusInitial_def]
      by_cases hx1 : x ∈ Metric.ball z₀ R₁
      · simp [hx1, Metric.ball_subset_ball hR.le hx1, hσ]
      · by_cases hx2 : x ∈ Metric.ball z₀ R₂ <;> simp [hx1, hx2, hσ]
    change ‖pksAnnulusInitial σ R₁ R₂ z₀ x‖ₑ ≤ ENNReal.ofReal σ
    rw [Real.eNorm_eq_ofReal (pksAnnulusInitial_nonneg hσ hR.le z₀ x)]
    exact ENNReal.ofReal_le_ofReal hpt
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · by_contra hlt; push Not at hlt
    let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z₀ R₂ \ Metric.closedBall z₀ R₁
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    have hU_ne : U.Nonempty := by
      refine ⟨z₀ + ((R₁ + R₂) / 2) • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩ <;>
        simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (show 0 ≤ (R₁ + R₂) / 2 by linarith), he0, mul_one,
          not_le] <;> linarith
    have hU_sub : U ⊆ {x : EuclideanSpace ℝ (Fin 2) |
        eLpNormEssSup (pksAnnulusInitial σ R₁ R₂ z₀) volume <
          ‖pksAnnulusInitial σ R₁ R₂ z₀ x‖ₑ} := by
      intro x hx
      have hx1 : x ∉ Metric.ball z₀ R₁ := fun h ↦ hx.2 (Metric.ball_subset_closedBall h)
      have hval : pksAnnulusInitial σ R₁ R₂ z₀ x = σ := by
        rw [pksAnnulusInitial_def, pksDiskInitial_of_mem hx.1, pksDiskInitial_of_notMem hx1,
          sub_zero]
      change
        eLpNormEssSup (pksAnnulusInitial σ R₁ R₂ z₀) volume < ‖pksAnnulusInitial σ R₁ R₂ z₀ x‖ₑ
      rwa [hval, Real.eNorm_eq_ofReal hσ]
    exact (hU_open.measure_pos volume hU_ne).ne'
      (measure_mono_null hU_sub (meas_eLpNormEssSup_lt (f := pksAnnulusInitial σ R₁ R₂ z₀)))

/-- Annular auxiliary function $h(s) := s^{-1}(e^{-R_1^2 s} - e^{-R_2^2 s})$. -/
def pksAnnulusAuxFun (R₁ R₂ s : ℝ) : ℝ :=
  (Real.exp (-R₁ ^ 2 * s) - Real.exp (-R₂ ^ 2 * s)) / s

theorem pksAnnulusAuxFun_def (R₁ R₂ s : ℝ) :
    pksAnnulusAuxFun R₁ R₂ s = (Real.exp (-R₁ ^ 2 * s) - Real.exp (-R₂ ^ 2 * s)) / s := by rfl

private lemma pksAnnulusAuxFun_eq_integral (R₁ R₂ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    pksAnnulusAuxFun R₁ R₂ s = ∫ u in (R₁ ^ 2)..(R₂ ^ 2), Real.exp (-s * u) := by
  have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hs)
    (a := R₁ ^ 2) (b := R₂ ^ 2)
  rw [integral_exp, smul_eq_mul] at hcomp
  rw [pksAnnulusAuxFun_def, hcomp, show -s * R₁ ^ 2 = -R₁ ^ 2 * s by ring,
    show -s * R₂ ^ 2 = -R₂ ^ 2 * s by ring]
  field_simp; ring

/-- Strict antitonicity of `pksAnnulusAuxFun R₁ R₂` on `(0, ∞)` when `0 ≤ R₁ < R₂`. -/
theorem strictAntiOn_pksAnnulusAuxFun {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictAntiOn (pksAnnulusAuxFun R₁ R₂) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rw [Set.mem_Ioi] at hs₁ hs₂
  rw [pksAnnulusAuxFun_eq_integral R₁ R₂ hs₁.ne', pksAnnulusAuxFun_eq_integral R₁ R₂ hs₂.ne']
  set a := R₁ ^ 2; set b := R₂ ^ 2; set m := (a + b) / 2
  have ha_nn : 0 ≤ a := sq_nonneg R₁
  have hab : a < b := sq_lt_sq' (by linarith) hR
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hm_pos : 0 < m := lt_of_le_of_lt ha_nn ham
  have hint (s u v : ℝ) : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume u v :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u v
  have hleft : ∫ t in a..m, Real.exp (-s₂ * t) ≤ ∫ t in a..m, Real.exp (-s₁ * t) :=
    intervalIntegral.integral_mono_on ham.le (hint s₂ a m) (hint s₁ a m) fun t ht ↦
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ha_nn])
  set δ : ℝ := Real.exp (-s₁ * b) * (1 - Real.exp (-(s₂ - s₁) * m))
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hright : ∫ t in m..b, (Real.exp (-s₂ * t) + δ) ≤ ∫ t in m..b, Real.exp (-s₁ * t) := by
    refine intervalIntegral.integral_mono_on hmb.le
      ((hint s₂ m b).add intervalIntegrable_const) (hint s₁ m b) fun t ht ↦ ?_
    have hdiff_eq : Real.exp (-s₁ * t) - Real.exp (-s₂ * t) =
        Real.exp (-s₁ * t) * (1 - Real.exp (-(s₂ - s₁) * t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h1 : Real.exp (-s₁ * b) ≤ Real.exp (-s₁ * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have h2 : 1 - Real.exp (-(s₂ - s₁) * m) ≤ 1 - Real.exp (-(s₂ - s₁) * t) := by
      linarith [Real.exp_le_exp.mpr (show -(s₂ - s₁) * t ≤ -(s₂ - s₁) * m by nlinarith [ht.1])]
    linarith [hdiff_eq, mul_le_mul h1 h2
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (Real.exp_pos _).le]
  rw [intervalIntegral.integral_add (hint s₂ m b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hright
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint s₁ a m) (hint s₁ m b)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint s₂ a m) (hint s₂ m b)
  nlinarith

/-- Continuity of `pksAnnulusAuxFun R₁ R₂` on `(0, ∞)`. -/
theorem continuousOn_pksAnnulusAuxFun (R₁ R₂ : ℝ) :
    ContinuousOn (pksAnnulusAuxFun R₁ R₂) (Set.Ioi 0) :=
  ContinuousOn.div
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    continuousOn_id fun _ hs ↦ (Set.mem_Ioi.mp hs).ne'

/-- Right limit `pksAnnulusAuxFun R₁ R₂ s → R₂ ^ 2 - R₁ ^ 2` as `s → 0⁺`. -/
theorem tendsto_pksAnnulusAuxFun_zero_right (R₁ R₂ : ℝ) :
    Tendsto (pksAnnulusAuxFun R₁ R₂) (𝓝[>] 0) (𝓝 (R₂ ^ 2 - R₁ ^ 2)) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-R₁ ^ 2 * s)) (-R₁ ^ 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-R₁ ^ 2)).exp).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-R₂ ^ 2 * s)) (-R₂ ^ 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-R₂ ^ 2)).exp).congr_deriv (by simp)
  have hslope := (hd1.sub hd2).tendsto_slope_zero_right
  rw [show -R₁ ^ 2 - -R₂ ^ 2 = R₂ ^ 2 - R₁ ^ 2 by ring] at hslope
  refine hslope.congr fun s ↦ ?_
  simp only [Pi.sub_apply, zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
    inv_mul_eq_div, pksAnnulusAuxFun_def]

/-- Limit `pksAnnulusAuxFun R₁ R₂ s → 0` as `s → +∞` when `0 ≤ R₁ ≤ R₂`. -/
theorem tendsto_pksAnnulusAuxFun_atTop {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    Tendsto (pksAnnulusAuxFun R₁ R₂) atTop (𝓝 0) := by
  have hzero : Tendsto (fun s : ℝ ↦ (2 : ℝ) * s⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s (hs : 0 < s)
  rw [Real.norm_eq_abs, pksAnnulusAuxFun_def, abs_div, abs_of_pos hs]
  have hle1 : Real.exp (-R₁ ^ 2 * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs.le)
  have hsub : Real.exp (-R₂ ^ 2 * s) ≤ Real.exp (-R₁ ^ 2 * s) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hR])
  have h1 : |Real.exp (-R₁ ^ 2 * s) - Real.exp (-R₂ ^ 2 * s)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hsub)]; linarith [Real.exp_pos (-R₂ ^ 2 * s)]
  exact (div_le_div_of_nonneg_right h1 hs.le).trans_eq (div_eq_mul_inv _ _)

/-- Surjectivity of `pksAnnulusAuxFun R₁ R₂` onto `(0, R₂ ^ 2 - R₁ ^ 2)` for `0 ≤ R₁ < R₂`. -/
theorem exists_pksAnnulusAuxFun_eq {R₁ R₂ y : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hy0 : 0 < y) (hy1 : y < R₂ ^ 2 - R₁ ^ 2) :
    ∃ s > 0, pksAnnulusAuxFun R₁ R₂ s = y := by
  obtain ⟨s₁, hs₁_pos, hs₁_gt⟩ : ∃ s₁ > 0, y < pksAnnulusAuxFun R₁ R₂ s₁ := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((tendsto_pksAnnulusAuxFun_zero_right R₁ R₂).eventually
        (Ioi_mem_nhds hy1)))
    refine ⟨r / 2, half_pos hr, h ?_ (half_pos hr)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  obtain ⟨s₂, hs₂_gt, hs₂_lt⟩ : ∃ s₂ > s₁, pksAnnulusAuxFun R₁ R₂ s₂ < y := by
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      ((tendsto_pksAnnulusAuxFun_atTop hR₁ hR.le).eventually (Iio_mem_nhds hy0))
    refine ⟨max (s₁ + 1) S, by linarith [le_max_left (s₁ + 1) S], hS _ (le_max_right _ _)⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' hs₂_gt.le
    ((continuousOn_pksAnnulusAuxFun R₁ R₂).mono fun _ hs ↦ Set.mem_Ioi.mpr (hs₁_pos.trans_le hs.1))
    ⟨hs₂_lt.le, hs₁_gt.le⟩
  exact ⟨s₀, hs₁_pos.trans_le hs₀_mem.1, hs₀_eq⟩

/-- Center heat weight of `pksAnnulusInitial σ R₁ R₂ z₀` for `0 ≤ R₁`, `0 ≤ R₂`, `0 < s`. -/
theorem pksHeatWeight_pksAnnulusInitial_center (σ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight (pksAnnulusInitial σ R₁ R₂ z₀) z₀ s =
      4 * π * σ * s * (Real.exp (-R₁ ^ 2 / (4 * s)) - Real.exp (-R₂ ^ 2 / (4 * s))) := by
  have h1 := integrable_exp_neg_sq_div_mul (pksDiskInitial σ R₂ z₀)
    (integrable_pksDiskInitial σ R₂ z₀) z₀ hs
  have h2 := integrable_exp_neg_sq_div_mul (pksDiskInitial σ R₁ z₀)
    (integrable_pksDiskInitial σ R₁ z₀) z₀ hs
  have hsub : pksHeatWeight (pksAnnulusInitial σ R₁ R₂ z₀) z₀ s =
      pksHeatWeight (pksDiskInitial σ R₂ z₀) z₀ s -
        pksHeatWeight (pksDiskInitial σ R₁ z₀) z₀ s := by
    rw [pksHeatWeight_def, pksHeatWeight_def, pksHeatWeight_def, ← integral_sub h1 h2]
    congr 1; ext x; rw [pksAnnulusInitial_def, mul_sub]
  rw [hsub, pksHeatWeight_pksDiskInitial_center σ hR₂ z₀ hs,
    pksHeatWeight_pksDiskInitial_center σ hR₁ z₀ hs]
  ring

/-- **Critical-time inverse-`h` upper bound for the annulus:** for `0 < σ`, `0 ≤ R₁ < R₂`, and
`8 < σ * (R₂ ^ 2 - R₁ ^ 2)`,
`pksCriticalTime (pksAnnulusInitial σ R₁ R₂ z₀) ≤ (4 * h⁻¹(L(M) / (σ * π)))⁻¹`. -/
theorem pksCriticalTime_le_pksAnnulusAuxInv {σ R₁ R₂ : ℝ} (hσ : 0 < σ) (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (hM : 8 < σ * (R₂ ^ 2 - R₁ ^ 2)) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksAnnulusInitial σ R₁ R₂ z₀) ≤
      (4 * strictAntiInvIoi (pksAnnulusAuxFun R₁ R₂)
        (pksThresholdMass (π * σ * (R₂ ^ 2 - R₁ ^ 2)) / (σ * π)))⁻¹ := by
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR.le
  have hn₀_int := integrable_pksAnnulusInitial σ R₁ R₂ z₀
  have hn₀_nn := pksAnnulusInitial_ae_nonneg hσ.le hR.le z₀
  have hmass := integral_pksAnnulusInitial σ hR₁ hR₂ z₀
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x := by
    rw [hmass]; nlinarith [pi_pos]
  have hM_pi : 8 * π < π * σ * (R₂ ^ 2 - R₁ ^ 2) := by linarith [hmass, hM_gt]
  set M := π * σ * (R₂ ^ 2 - R₁ ^ 2); set y := pksThresholdMass M / (σ * π)
  have hdiff_pos : 0 < R₂ ^ 2 - R₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hR)
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hy_eq : y = pksThresholdRatio M * (R₂ ^ 2 - R₁ ^ 2) := by
    dsimp only [y]; rw [pksThresholdRatio_eq_div hM_pos.ne']
    have hpi : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'; dsimp only [M]; field_simp
  have hy0 : 0 < y := by rw [hy_eq]; exact mul_pos (pksThresholdRatio_pos hM_pi) hdiff_pos
  have hy1 : y < R₂ ^ 2 - R₁ ^ 2 := by
    rw [hy_eq]; exact mul_lt_of_lt_one_left hdiff_pos (pksThresholdRatio_lt_one hM_pi)
  obtain ⟨v₀, hv₀_pos, hv₀_eq⟩ := exists_pksAnnulusAuxFun_eq hR₁ hR hy0 hy1
  have hinv_eq : strictAntiInvIoi (pksAnnulusAuxFun R₁ R₂) y = v₀ :=
    strictAntiInvIoi_eq_of_eq (strictAntiOn_pksAnnulusAuxFun hR₁ hR) hv₀_pos hv₀_eq
  set T₀ : ℝ := (4 * v₀)⁻¹
  have hT₀_pos : 0 < T₀ := by positivity
  have hhw : pksHeatWeight (pksAnnulusInitial σ R₁ R₂ z₀) z₀ T₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x) := by
    rw [pksHeatWeight_pksAnnulusInitial_center σ hR₁ hR₂ z₀ hT₀_pos, hmass]
    have h4T : (4 * T₀)⁻¹ = v₀ := by
      dsimp only [T₀]; have hvne : v₀ ≠ 0 := hv₀_pos.ne'; field_simp
    have hfun : 4 * π * σ * T₀ * (Real.exp (-R₁ ^ 2 / (4 * T₀)) - Real.exp (-R₂ ^ 2 / (4 * T₀))) =
        σ * π * pksAnnulusAuxFun R₁ R₂ v₀ := by
      rw [pksAnnulusAuxFun_def, show -R₁ ^ 2 / (4 * T₀) = -R₁ ^ 2 * v₀ by rw [div_eq_mul_inv, h4T],
        show -R₂ ^ 2 / (4 * T₀) = -R₂ ^ 2 * v₀ by rw [div_eq_mul_inv, h4T]]
      have hvne : v₀ ≠ 0 := hv₀_pos.ne'; dsimp only [T₀]; field_simp
    rw [hfun, hv₀_eq]; dsimp only [y]
    have hpi : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'; dsimp only [M]; field_simp
  rw [hinv_eq]
  exact (pksCriticalTime_le_at hn₀_int hn₀_nn hM_gt z₀).trans_eq
    (pksCriticalTimeAt_eq_of_heatWeight_eq hn₀_int hn₀_nn hM_gt hT₀_pos hhw)

/-- **Maximal existence time upper bound for annular initial data** via the inverse auxiliary
function. -/
theorem maximalExistenceTime_le_pksAnnulusAuxInv {σ R₁ R₂ : ℝ} (hσ : 0 < σ) (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (hM : 8 < σ * (R₂ ^ 2 - R₁ ^ 2)) {z₀ : EuclideanSpace ℝ (Fin 2)}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo (pksAnnulusInitial σ R₁ R₂ z₀) T_star n) :
    T_star.toReal ≤ (4 * strictAntiInvIoi (pksAnnulusAuxFun R₁ R₂)
        (pksThresholdMass (π * σ * (R₂ ^ 2 - R₁ ^ 2)) / (σ * π)))⁻¹ ∧
      T_star ≤ ENNReal.ofReal (4 * strictAntiInvIoi (pksAnnulusAuxFun R₁ R₂)
        (pksThresholdMass (π * σ * (R₂ ^ 2 - R₁ ^ 2)) / (σ * π)))⁻¹ := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x := by
    rw [integral_pksAnnulusInitial σ hR₁ (hR₁.trans hR.le) z₀]; nlinarith [pi_pos]
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM_gt
  have hup := pksCriticalTime_le_pksAnnulusAuxInv hσ hR₁ hR hM z₀
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

/-- Centered second-moment integrability for `pksAnnulusInitial σ R₁ R₂ z₀`. -/
theorem integrable_norm_sub_sq_mul_pksAnnulusInitial (σ R₁ R₂ : ℝ)
    (z₀ w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - w‖ ^ 2 * pksAnnulusInitial σ R₁ R₂ z₀ x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - w‖ ^ 2 * pksAnnulusInitial σ R₁ R₂ z₀ x) =
      fun x ↦ ‖x - w‖ ^ 2 * pksDiskInitial σ R₂ z₀ x -
        ‖x - w‖ ^ 2 * pksDiskInitial σ R₁ z₀ x := by
    ext x; rw [pksAnnulusInitial_def, mul_sub]
  rw [heq]
  exact (integrable_norm_sub_sq_mul_pksDiskInitial σ R₂ z₀ w).sub
    (integrable_norm_sub_sq_mul_pksDiskInitial σ R₁ z₀ w)

/-- Normalized barycenter of `pksAnnulusInitial σ R₁ R₂ z₀` equals `z₀` for `σ ≠ 0` and
`0 ≤ R₁ < R₂`. -/
theorem pksVirialBarycenter_pksAnnulusInitial {σ R₁ R₂ : ℝ} (hσ : σ ≠ 0) (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksVirialBarycenter (pksAnnulusInitial σ R₁ R₂ z₀) = z₀ := by
  have hn₀_int := integrable_pksAnnulusInitial σ R₁ R₂ z₀
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ (2 : ℝ) * pksAnnulusInitial σ R₁ R₂ z₀ x) := by
    simpa only [sub_zero, Real.rpow_two] using
      integrable_norm_sub_sq_mul_pksAnnulusInitial σ R₁ R₂ z₀ 0
  have hM : ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x ≠ 0 := by
    rw [integral_pksAnnulusInitial σ hR₁ (hR₁.trans hR.le) z₀]
    exact mul_ne_zero (mul_ne_zero pi_ne_zero hσ) (sub_pos.mpr (sq_lt_sq' (by linarith) hR)).ne'
  exact pksVirialBarycenter_eq_of_isRadiallySymmetricAt hn₀_int hM
    (integrable_smul_of_rpow hn₀_int (by norm_num : (1 : ℝ) ≤ 2) h2_int)
    (isRadiallySymmetricAt_pksAnnulusInitial σ R₁ R₂ z₀)

/-- Exact $2$-variance of an annular uniform initial datum:
`pksBetaVariance (pksAnnulusInitial σ R₁ R₂ z₀) 2 = (R₂ ^ 2 + R₁ ^ 2) / 2` for `σ ≠ 0` and
`0 < R₁ < R₂`. -/
theorem pksBetaVariance_two_pksAnnulusInitial {σ R₁ R₂ : ℝ} (hσ : σ ≠ 0) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksBetaVariance (pksAnnulusInitial σ R₁ R₂ z₀) 2 = (R₂ ^ 2 + R₁ ^ 2) / 2 := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  rw [pksBetaVariance_two, pksVirialBarycenter_pksAnnulusInitial hσ hR₁.le hR z₀,
    integral_pksAnnulusInitial σ hR₁.le hR₂.le z₀]
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - z₀‖ ^ 2 * pksAnnulusInitial σ R₁ R₂ z₀ x =
      (∫ x, ‖x - z₀‖ ^ 2 * pksDiskInitial σ R₂ z₀ x) -
        (∫ x, ‖x - z₀‖ ^ 2 * pksDiskInitial σ R₁ z₀ x) := by
    rw [← integral_sub (integrable_norm_sub_sq_mul_pksDiskInitial σ R₂ z₀ z₀)
      (integrable_norm_sub_sq_mul_pksDiskInitial σ R₁ z₀ z₀)]
    congr 1; ext x; rw [pksAnnulusInitial_def, mul_sub]
  have hdisk (r : ℝ) (hr : 0 < r) :
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - z₀‖ ^ 2 * pksDiskInitial σ r z₀ x =
        (π * σ * r ^ 2) * (r ^ 2 / 2) := by
    have hV := pksBetaVariance_two_pksDiskInitial hσ hr z₀
    rw [pksBetaVariance_two, pksVirialBarycenter_pksDiskInitial hσ hr z₀,
      integral_pksDiskInitial σ hr.le z₀] at hV
    have hM_ne : π * σ * r ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero pi_ne_zero hσ) (pow_ne_zero 2 hr.ne')
    calc ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - z₀‖ ^ 2 * pksDiskInitial σ r z₀ x
        = (π * σ * r ^ 2) * ((π * σ * r ^ 2)⁻¹ *
            ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - z₀‖ ^ 2 * pksDiskInitial σ r z₀ x) := by
          field_simp
      _ = (π * σ * r ^ 2) * (r ^ 2 / 2) := by rw [hV]
  rw [hsplit, hdisk R₂ hR₂, hdisk R₁ hR₁]
  have hpi : π ≠ 0 := pi_ne_zero
  have hdiff : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith) hR)).ne'
  field_simp; ring

/-- **Uniform bounds for annular uniform initial data:**
for `0 < σ`, `0 < R₁ < R₂`, and `8 < σ * (R₂ ^ 2 - R₁ ^ 2)`,
`e⁻¹ (R₂² - R₁²) / (4 ln(1 + (M - 8π)/(2M))) ≤ T^*_c(n₀)` and
`T^*_c(n₀) ≤ (R₂² + R₁²) / (8 ln(1 + (M - 8π)/(2M)))`. -/
theorem pksAnnulusInitial_uniform_bounds {σ R₁ R₂ : ℝ} (hσ : 0 < σ) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hM : 8 < σ * (R₂ ^ 2 - R₁ ^ 2)) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-1) * (R₂ ^ 2 - R₁ ^ 2) / (4 * Real.log (1 + (π * σ * (R₂ ^ 2 - R₁ ^ 2) - 8 * π) /
        (2 * (π * σ * (R₂ ^ 2 - R₁ ^ 2))))) ≤
        pksCriticalTime (pksAnnulusInitial σ R₁ R₂ z₀) ∧
      pksCriticalTime (pksAnnulusInitial σ R₁ R₂ z₀) ≤
        (R₂ ^ 2 + R₁ ^ 2) / (8 * Real.log (1 + (π * σ * (R₂ ^ 2 - R₁ ^ 2) - 8 * π) /
          (2 * (π * σ * (R₂ ^ 2 - R₁ ^ 2))))) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hn₀_int := integrable_pksAnnulusInitial σ R₁ R₂ z₀
  have hn₀_nn := pksAnnulusInitial_ae_nonneg hσ.le hR.le z₀
  have hmass := integral_pksAnnulusInitial σ hR₁.le hR₂.le z₀
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x := by
    rw [hmass]; nlinarith [pi_pos]
  have hM_pi : 8 * π < π * σ * (R₂ ^ 2 - R₁ ^ 2) := by linarith [hmass, hM_gt]
  refine ⟨?_, ?_⟩
  · have hlow := pksCriticalTime_ge_linfty hn₀_int (memLp_pksAnnulusInitial σ R₁ R₂ z₀ ⊤)
      hn₀_nn hM_gt
    rw [hmass, eLpNormEssSup_pksAnnulusInitial_eq hσ.le hR₁.le hR z₀,
      ENNReal.toReal_ofReal hσ.le] at hlow
    refine le_trans (le_of_eq ?_) hlow
    have hpi : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'
    have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hlog : Real.log (1 + (π * σ * (R₂ ^ 2 - R₁ ^ 2) - 8 * π) /
        (2 * (π * σ * (R₂ ^ 2 - R₁ ^ 2)))) ≠ 0 := (log_inv_pksThresholdRatio_pos hM_pi).ne'
    rw [Real.exp_neg]; field_simp
  · have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x‖ ^ 2 * pksAnnulusInitial σ R₁ R₂ z₀ x) := by
      simpa only [sub_zero] using integrable_norm_sub_sq_mul_pksAnnulusInitial σ R₁ R₂ z₀ 0
    have hup := pksCriticalTime_le_pksUpperBoundFour hn₀_int hn₀_nn hM_gt h2_int
    rw [pksUpperBoundFour_def, pksBetaVariance_two_pksAnnulusInitial hσ.ne' hR₁ hR z₀, hmass]
      at hup
    exact hup.trans_eq (by ring)

/-- **Uniform maximal existence time upper bound for annular initial data.** -/
theorem maximalExistenceTime_le_pksAnnulus_uniform {σ R₁ R₂ : ℝ} (hσ : 0 < σ) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hM : 8 < σ * (R₂ ^ 2 - R₁ ^ 2)) {z₀ : EuclideanSpace ℝ (Fin 2)}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo (pksAnnulusInitial σ R₁ R₂ z₀) T_star n) :
    T_star.toReal ≤
        (R₂ ^ 2 + R₁ ^ 2) / (8 * Real.log (1 + (π * σ * (R₂ ^ 2 - R₁ ^ 2) - 8 * π) /
          (2 * (π * σ * (R₂ ^ 2 - R₁ ^ 2))))) ∧
      T_star ≤ ENNReal.ofReal
        ((R₂ ^ 2 + R₁ ^ 2) / (8 * Real.log (1 + (π * σ * (R₂ ^ 2 - R₁ ^ 2) - 8 * π) /
          (2 * (π * σ * (R₂ ^ 2 - R₁ ^ 2)))))) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksAnnulusInitial σ R₁ R₂ z₀ x := by
    rw [integral_pksAnnulusInitial σ hR₁.le (hR₁.trans hR).le z₀]; nlinarith [pi_pos]
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM_gt
  have hup := (pksAnnulusInitial_uniform_bounds hσ hR₁ hR hM z₀).2
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

end AnnulusExample

end Papers.arxiv_2306_07076

end
