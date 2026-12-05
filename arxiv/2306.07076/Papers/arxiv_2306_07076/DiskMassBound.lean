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

public import Papers.arxiv_2306_07076.CriticalTime

/-!
# Disk-Mass Blow-Up Bound $T^*_{c_2}$ and Radial CDF Characterizations

Formalizes Corollary 2.4 (1) (`corapplica1` (1), `\eqref{tdeuxc}`, `\eqref{radial}`, `\eqref{sup}`),
its translation remark, and the radial cumulative distribution properties in Remark 2.7 (`remgz`)
in Section 2 of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo`:
  center-dependent and global disk-mass upper bounds $T^*_{c_2}(z)$ and $T^*_{c_2}(n_0)$.
* `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_lt_top`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_lt_top`,
  `Papers.arxiv_2306_07076.pksCriticalTimeAt_le_pksUpperBoundTwoPoint`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundTwo`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundTwo`:
  finiteness and blow-up bounds $T^* \le T^*_c(n_0) \le T^*_{c_2}(n_0) < \infty$.
* `Papers.arxiv_2306_07076.pksDiskMass_le_origin_of_radiallyNonincreasing`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_eq_origin_of_radiallyNonincreasing`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt`:
  origin and center reduction for radially non-increasing initial data.
* `Papers.arxiv_2306_07076.pksRadialCdf_Ico_subset_range`,
  `Papers.arxiv_2306_07076.range_pksRadialCdf_eq_Ico_or_Icc`,
  `Papers.arxiv_2306_07076.ae_eq_zero_annulus_of_pksRadialCdf_eq`,
  `Papers.arxiv_2306_07076.pksRadialCdf_lt_one_of_strictMonoOn`,
  `Papers.arxiv_2306_07076.pksRadialQuantile_pksRadialCdf_of_strictMonoOn`,
  `Papers.arxiv_2306_07076.pksRadialCdf_compact_support_iff`:
  range dichotomy, annulus vanishing, strict-monotonicity inversion, and compact-support
  characterization of $g_z(\rho)$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica1` (1), `\eqref{tdeuxc}`, `\eqref{radial}`, `\eqref{sup}`, and translation
    remark (`lines 1024–1045`, `1121–1125`, `1253–1381`): `pksUpperBoundTwoPoint`,
    `pksUpperBoundTwo`, `pksUpperBoundTwoPoint_lt_top`, `pksUpperBoundTwo_lt_top`,
    `pksCriticalTimeAt_le_pksUpperBoundTwoPoint`, `pksCriticalTime_le_pksUpperBoundTwo`,
    `maximalExistenceTime_le_pksUpperBoundTwo`,
    `pksDiskMass_le_origin_of_radiallyNonincreasing`,
    `pksUpperBoundTwo_eq_origin_of_radiallyNonincreasing`,
    `pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt`.
  * `remgz` (`lines 1134–1181`): `pksRadialCdf_Ico_subset_range`,
    `range_pksRadialCdf_eq_Ico_or_Icc`, `ae_eq_zero_annulus_of_pksRadialCdf_eq`,
    `pksRadialCdf_lt_one_of_strictMonoOn`, `pksRadialQuantile_pksRadialCdf_of_strictMonoOn`,
    `pksRadialCdf_compact_support_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. Disk-Mass Bound `T^*_{c_2}` -/

section DiskMassBound

/-- Center-dependent disk-mass upper bound
$T^*_{c_2}(z) := \inf_{\rho > 0} \frac{\rho^2}{4 \ln_+(\mathcal{M}_z(\rho) / L(M))}$
in `ℝ≥0∞`. -/
@[expose]
def pksUpperBoundTwoPoint (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨅ ρ : Set.Ioi (0 : ℝ),
    if pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) < pksDiskMass n₀ z ρ.1 then
      ENNReal.ofReal (ρ.1 ^ 2 / (4 * Real.log (pksDiskMass n₀ z ρ.1 /
        pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))))
    else ⊤

theorem pksUpperBoundTwoPoint_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundTwoPoint n₀ z =
      ⨅ ρ : Set.Ioi (0 : ℝ),
        if pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) < pksDiskMass n₀ z ρ.1 then
          ENNReal.ofReal (ρ.1 ^ 2 / (4 * Real.log (pksDiskMass n₀ z ρ.1 /
            pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))))
        else ⊤ := rfl

@[simp, grind =]
theorem pksUpperBoundTwoPoint_zero_fun (z : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundTwoPoint 0 z = ⊤ := by
  simp [pksUpperBoundTwoPoint_def]

/-- Global disk-mass upper bound $T^*_{c_2}(n_0) := \inf_{z \in \mathbb{R}^2} T^*_{c_2}(z)$. -/
@[expose]
def pksUpperBoundTwo (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  ⨅ z : EuclideanSpace ℝ (Fin 2), pksUpperBoundTwoPoint n₀ z

theorem pksUpperBoundTwo_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksUpperBoundTwo n₀ = ⨅ z : EuclideanSpace ℝ (Fin 2), pksUpperBoundTwoPoint n₀ z := rfl

@[simp, grind =]
theorem pksUpperBoundTwo_zero_fun : pksUpperBoundTwo 0 = ⊤ := by
  simp [pksUpperBoundTwo_def]

/-- Spatial translation covariance of `pksUpperBoundTwoPoint`. -/
theorem pksUpperBoundTwoPoint_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundTwoPoint (fun x ↦ n₀ (x + z₀)) z = pksUpperBoundTwoPoint n₀ (z + z₀) := by
  rw [pksUpperBoundTwoPoint_def, pksUpperBoundTwoPoint_def]
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ (x + z₀) =
      ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := integral_add_right_eq_self n₀ z₀
  simp_rw [hmass, pksDiskMass_translate]

/-- Spatial translation invariance of `pksUpperBoundTwo`. -/
theorem pksUpperBoundTwo_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundTwo (fun x ↦ n₀ (x + z₀)) = pksUpperBoundTwo n₀ := by
  rw [pksUpperBoundTwo_def, pksUpperBoundTwo_def]
  simp_rw [pksUpperBoundTwoPoint_translate]
  refine le_antisymm (le_iInf fun w ↦ iInf_le_of_le (w - z₀) (by simp))
    (le_iInf fun z ↦ iInf_le _ (z + z₀))

/-- Finiteness of the center-dependent disk-mass bound `T^*_{c_2}(z)` for supercritical `n₀`. -/
theorem pksUpperBoundTwoPoint_lt_top {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundTwoPoint n₀ z < ⊤ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  have hL_lt : L < M := pksThresholdMass_lt_self hM
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_pksDiskMass_atTop hn₀_int z).eventually
    (Ioi_mem_nhds hL_lt))
  set ρ : ℝ := max R 1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hρ_gt : L < pksDiskMass n₀ z ρ := hR ρ (le_max_left R 1)
  rw [pksUpperBoundTwoPoint_def]
  refine lt_of_le_of_lt (iInf_le _ ⟨ρ, hρ_pos⟩) ?_
  split_ifs with hcond
  · exact ENNReal.ofReal_lt_top
  · exact absurd hρ_gt hcond

/-- **Finiteness of `T^*_{c_2}`:** if `n₀ ∈ L¹(ℝ²)` has `M > 8π`, `pksUpperBoundTwo n₀ < ⊤`. -/
theorem pksUpperBoundTwo_lt_top {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksUpperBoundTwo n₀ < ⊤ :=
  lt_of_le_of_lt (iInf_le _ 0) (pksUpperBoundTwoPoint_lt_top hn₀_int hM 0)

/-- Centerwise critical-time bound `T^*_{c, z}(n₀) ≤ T^*_{c_2}(z)`. -/
theorem pksCriticalTimeAt_le_pksUpperBoundTwoPoint {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt n₀ z ≤ (pksUpperBoundTwoPoint n₀ z).toReal ∧
      ENNReal.ofReal (pksCriticalTimeAt n₀ z) ≤ pksUpperBoundTwoPoint n₀ z := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  set Tz : ℝ := pksCriticalTimeAt n₀ z
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  have hTz_pos : 0 < Tz := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  have hbound : ENNReal.ofReal Tz ≤ pksUpperBoundTwoPoint n₀ z := by
    rw [pksUpperBoundTwoPoint_def]
    refine le_iInf fun ρ ↦ ?_
    have hρ : 0 < ρ.1 := ρ.2
    split_ifs with hLρ
    · refine ENNReal.ofReal_le_ofReal ?_
      change L < pksDiskMass n₀ z ρ.1 at hLρ
      have hexp_mul_le : Real.exp (-ρ.1 ^ 2 / (4 * Tz)) * pksDiskMass n₀ z ρ.1 ≤ L := by
        have hhw_L : pksHeatWeight n₀ z Tz = L :=
          pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z
        rw [← hhw_L, pksHeatWeight_def, pksDiskMass_def, ← integral_const_mul]
        have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Real.exp (-ρ.1 ^ 2 / (4 * Tz)) * n₀ x) (Metric.ball z ρ.1) :=
          (hn₀_int.const_mul _).integrableOn
        have hint_hw : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Real.exp (-‖x - z‖ ^ 2 / (4 * Tz)) * n₀ x) :=
          integrable_exp_neg_sq_div_mul n₀ hn₀_int z hTz_pos
        calc ∫ x in Metric.ball z ρ.1, Real.exp (-ρ.1 ^ 2 / (4 * Tz)) * n₀ x
            ≤ ∫ x in Metric.ball z ρ.1, Real.exp (-‖x - z‖ ^ 2 / (4 * Tz)) * n₀ x := by
              refine setIntegral_mono_ae_restrict hint_ball hint_hw.integrableOn ?_
              filter_upwards [ae_restrict_mem measurableSet_ball,
                ae_restrict_of_ae hn₀_nn] with x hx hxnn
              rw [Metric.mem_ball, dist_eq_norm] at hx
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hxnn
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_right
                (sq_le_sq' (by linarith [norm_nonneg (x - z)]) hx.le) (by positivity)
          _ ≤ ∫ x : EuclideanSpace ℝ (Fin 2),
                Real.exp (-‖x - z‖ ^ 2 / (4 * Tz)) * n₀ x := by
              refine setIntegral_le_integral hint_hw ?_
              filter_upwards [hn₀_nn] with x hx
              exact mul_nonneg (Real.exp_pos _).le hx
      have hlog_pos : 0 < Real.log (pksDiskMass n₀ z ρ.1 / L) :=
        Real.log_pos ((one_lt_div hL_pos).mpr hLρ)
      have hdiv_le : pksDiskMass n₀ z ρ.1 / L ≤ Real.exp (ρ.1 ^ 2 / (4 * Tz)) := by
        rw [div_le_iff₀ hL_pos]
        calc pksDiskMass n₀ z ρ.1
            = Real.exp (ρ.1 ^ 2 / (4 * Tz)) *
                (Real.exp (-ρ.1 ^ 2 / (4 * Tz)) * pksDiskMass n₀ z ρ.1) := by
              rw [← mul_assoc, ← Real.exp_add,
                show ρ.1 ^ 2 / (4 * Tz) + -ρ.1 ^ 2 / (4 * Tz) = 0 by ring,
                Real.exp_zero, one_mul]
          _ ≤ Real.exp (ρ.1 ^ 2 / (4 * Tz)) * L :=
              mul_le_mul_of_nonneg_left hexp_mul_le (Real.exp_pos _).le
      have hlog_le : Real.log (pksDiskMass n₀ z ρ.1 / L) ≤ ρ.1 ^ 2 / (4 * Tz) := by
        calc Real.log (pksDiskMass n₀ z ρ.1 / L)
            ≤ Real.log (Real.exp (ρ.1 ^ 2 / (4 * Tz))) :=
              Real.log_le_log (div_pos (hL_pos.trans hLρ) hL_pos) hdiv_le
          _ = ρ.1 ^ 2 / (4 * Tz) := Real.log_exp _
      rw [le_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < 4) hlog_pos)]
      have h1 : 4 * Tz * Real.log (pksDiskMass n₀ z ρ.1 / L) ≤ ρ.1 ^ 2 := by
        have := (le_div_iff₀' (mul_pos (by positivity : (0 : ℝ) < 4) hTz_pos)).mp hlog_le
        linarith
      linarith
    · exact le_top
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (pksUpperBoundTwoPoint_lt_top hn₀_int hM z).ne).mp
    hbound, hbound⟩

/-- **Critical-time upper bound `T^*_c(n_0) ≤ T^*_{c_2}`** via the optimal disk-mass infimum. -/
theorem pksCriticalTime_le_pksUpperBoundTwo {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksCriticalTime n₀ ≤ (pksUpperBoundTwo n₀).toReal ∧
      ENNReal.ofReal (pksCriticalTime n₀) ≤ pksUpperBoundTwo n₀ := by
  have hbound : ENNReal.ofReal (pksCriticalTime n₀) ≤ pksUpperBoundTwo n₀ := by
    rw [pksUpperBoundTwo_def]
    refine le_iInf fun z ↦ ?_
    exact (ENNReal.ofReal_le_ofReal (pksCriticalTime_le_at hn₀_int hn₀_nn hM z)).trans
      (pksCriticalTimeAt_le_pksUpperBoundTwoPoint hn₀_int hn₀_nn hM z).2
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (pksUpperBoundTwo_lt_top hn₀_int hM).ne).mp hbound,
    hbound⟩

/-- **Maximal existence time upper bound `T^* ≤ T^*_{c_2}`** for nonnegative mild solutions. -/
theorem maximalExistenceTime_le_pksUpperBoundTwo {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    T_star ≤ pksUpperBoundTwo n₀ ∧ T_star.toReal ≤ (pksUpperBoundTwo n₀).toReal := by
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hc2 := pksCriticalTime_le_pksUpperBoundTwo hn.integrable_initial hn.nonneg_initial hM
  exact ⟨htc.2.trans hc2.2, htc.1.trans hc2.1⟩

/-- **Origin maximality of disk mass for radially non-increasing data:**
if `n₀ ∈ L¹(ℝ²)` is radially non-increasing around `0`, then
`pksDiskMass n₀ z ρ ≤ pksDiskMass n₀ 0 ρ` for all `z : ℝ²` and `ρ : ℝ`. -/
theorem pksDiskMass_le_origin_of_radiallyNonincreasing {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀)
    (hrd : IsRadiallyNonincreasingAt n₀ 0) (z : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    pksDiskMass n₀ z ρ ≤ pksDiskMass n₀ 0 ρ := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [pksDiskMass_eq_zero_of_nonpos n₀ z hρ, pksDiskMass_eq_zero_of_nonpos n₀ 0 hρ]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 ρ
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z ρ
  let U : Set (EuclideanSpace ℝ (Fin 2)) := A ∩ B
  have hA_meas : MeasurableSet A := measurableSet_ball
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hU_meas : MeasurableSet U := hA_meas.inter hB_meas
  have hAU_disj : Disjoint U (A \ U) := disjoint_sdiff_self_right
  have hBU_disj : Disjoint U (B \ U) := disjoint_sdiff_self_right
  have hAU_eq : U ∪ (A \ U) = A := Set.union_sdiff_cancel Set.inter_subset_left
  have hBU_eq : U ∪ (B \ U) = B := Set.union_sdiff_cancel Set.inter_subset_right
  have hvol_eq : volume (B \ U) = volume (A \ U) := by
    have hA_vol : volume U + volume (A \ U) = volume A := by
      rw [← measure_union hAU_disj (hA_meas.diff hU_meas), hAU_eq]
    have hB_vol : volume U + volume (B \ U) = volume B := by
      rw [← measure_union hBU_disj (hB_meas.diff hU_meas), hBU_eq]
    have hAB_vol : volume A = volume B := by
      simp only [A, B, volume.addHaar_ball_center]
    have hU_fin : volume U ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left)
    exact (ENNReal.add_right_inj hU_fin).mp (hB_vol.trans (hAB_vol.symm.trans hA_vol.symm))
  have hvol_real_eq : volume.real (B \ U) = volume.real (A \ U) := by
    simp only [measureReal_def, hvol_eq]
  set w : EuclideanSpace ℝ (Fin 2) := ρ • EuclideanSpace.single 0 (1 : ℝ)
  have hw_norm : ‖w‖ = ρ := by
    have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [norm_smul, Real.norm_of_nonneg hρ.le, he0, mul_one]
  have h_le_w : ∀ y ∈ B \ U, n₀ y ≤ n₀ w := by
    intro y hy
    have hy_not_A : y ∉ A := fun hyA ↦ hy.2 ⟨hyA, hy.1⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_not_A
    have hny : n₀ (y + 0) ≤ n₀ (w + 0) :=
      (isRadiallyNonincreasingAt_iff n₀ 0).mp hrd (by simpa [hw_norm] using hy_not_A)
    simpa using hny
  have h_w_le : ∀ x ∈ A \ U, n₀ w ≤ n₀ x := by
    intro x hx
    have hxA : x ∈ A := hx.1
    rw [Metric.mem_ball, dist_zero_right] at hxA
    have hnx : n₀ (w + 0) ≤ n₀ (x + 0) :=
      (isRadiallyNonincreasingAt_iff n₀ 0).mp hrd (by simpa [hw_norm] using hxA.le)
    simpa using hnx
  have hint_BU : ∫ y in B \ U, n₀ y ≤ n₀ w * volume.real (B \ U) := by
    have hfin : volume (B \ U) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
    calc ∫ y in B \ U, n₀ y
        ≤ ∫ _ in B \ U, n₀ w := by
          refine setIntegral_mono_ae_restrict hn₀_int.integrableOn
            (integrableOn_const (hs := hfin)) ?_
          filter_upwards [ae_restrict_mem (hB_meas.diff hU_meas)] with y hy
          exact h_le_w y hy
      _ = n₀ w * volume.real (B \ U) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hint_AU : n₀ w * volume.real (A \ U) ≤ ∫ x in A \ U, n₀ x := by
    have hfin : volume (A \ U) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
    calc n₀ w * volume.real (A \ U)
        = ∫ _ in A \ U, n₀ w := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A \ U, n₀ x := by
          refine setIntegral_mono_ae_restrict (integrableOn_const (hs := hfin))
            hn₀_int.integrableOn ?_
          filter_upwards [ae_restrict_mem (hA_meas.diff hU_meas)] with x hx
          exact h_w_le x hx
  have hsplit_B : pksDiskMass n₀ z ρ = (∫ y in U, n₀ y) + ∫ y in B \ U, n₀ y := by
    rw [pksDiskMass_def]
    change ∫ x in B, n₀ x = (∫ y in U, n₀ y) + ∫ y in B \ U, n₀ y
    have hu := setIntegral_union hBU_disj (hB_meas.diff hU_meas)
      hn₀_int.integrableOn hn₀_int.integrableOn
    rwa [hBU_eq] at hu
  have hsplit_A : pksDiskMass n₀ 0 ρ = (∫ x in U, n₀ x) + ∫ x in A \ U, n₀ x := by
    rw [pksDiskMass_def]
    change ∫ x in A, n₀ x = (∫ x in U, n₀ x) + ∫ x in A \ U, n₀ x
    have hu := setIntegral_union hAU_disj (hA_meas.diff hU_meas)
      hn₀_int.integrableOn hn₀_int.integrableOn
    rwa [hAU_eq] at hu
  calc pksDiskMass n₀ z ρ
      = (∫ y in U, n₀ y) + ∫ y in B \ U, n₀ y := hsplit_B
    _ ≤ (∫ y in U, n₀ y) + n₀ w * volume.real (B \ U) := add_le_add le_rfl hint_BU
    _ = (∫ x in U, n₀ x) + n₀ w * volume.real (A \ U) := by rw [hvol_real_eq]
    _ ≤ (∫ x in U, n₀ x) + ∫ x in A \ U, n₀ x := add_le_add le_rfl hint_AU
    _ = pksDiskMass n₀ 0 ρ := hsplit_A.symm

/-- **Origin reduction of `T^*_{c_2}` for radially non-increasing data**. -/
theorem pksUpperBoundTwo_eq_origin_of_radiallyNonincreasing {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (hrd : IsRadiallyNonincreasingAt n₀ 0) :
    pksUpperBoundTwo n₀ = pksUpperBoundTwoPoint n₀ 0 := by
  refine le_antisymm (iInf_le _ 0) (le_iInf fun z ↦ ?_)
  rw [pksUpperBoundTwoPoint_def, pksUpperBoundTwoPoint_def]
  refine iInf_mono fun ρ ↦ ?_
  set L : ℝ := pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  have hmass_le : pksDiskMass n₀ z ρ.1 ≤ pksDiskMass n₀ 0 ρ.1 :=
    pksDiskMass_le_origin_of_radiallyNonincreasing hn₀_int hrd z ρ.1
  split_ifs with h0 hz hz'
  · refine ENNReal.ofReal_le_ofReal ?_
    have hlog_z : 0 < Real.log (pksDiskMass n₀ z ρ.1 / L) :=
      Real.log_pos ((one_lt_div hL_pos).mpr hz)
    have hlog_le : Real.log (pksDiskMass n₀ z ρ.1 / L) ≤
        Real.log (pksDiskMass n₀ 0 ρ.1 / L) :=
      Real.log_le_log (div_pos (hL_pos.trans hz) hL_pos)
        (div_le_div_of_nonneg_right hmass_le hL_pos.le)
    exact div_le_div_of_nonneg_left (sq_nonneg ρ.1) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  · exact le_top
  · exact absurd (lt_of_lt_of_le hz' hmass_le) h0
  · exact le_top

/-- **Center reduction of `T^*_{c_2}` for `z₀`-radially non-increasing data:** if `n₀ ∈ L¹(ℝ²)`
has mass `M > 8π` and is radially non-increasing around `z₀`, then
`pksUpperBoundTwo n₀ = pksUpperBoundTwoPoint n₀ z₀`. -/
theorem pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hrd : IsRadiallyNonincreasingAt n₀ z₀) :
    pksUpperBoundTwo n₀ = pksUpperBoundTwoPoint n₀ z₀ := by
  let m₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ n₀ (x + z₀)
  have hm₀_int : Integrable m₀ := hn₀_int.comp_add_right z₀
  have hm₀_M : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), m₀ x := by
    simpa [m₀, integral_add_right_eq_self] using hM
  have hm₀_rd : IsRadiallyNonincreasingAt m₀ 0 := by
    simpa [m₀, isRadiallyNonincreasingAt_def] using hrd
  calc pksUpperBoundTwo n₀
      = pksUpperBoundTwo m₀ := (pksUpperBoundTwo_translate n₀ z₀).symm
    _ = pksUpperBoundTwoPoint m₀ 0 :=
        pksUpperBoundTwo_eq_origin_of_radiallyNonincreasing hm₀_int hm₀_M hm₀_rd
    _ = pksUpperBoundTwoPoint n₀ z₀ := by
        dsimp only [m₀]
        rw [pksUpperBoundTwoPoint_translate, zero_add]

end DiskMassBound

/-! ### 2. Radial CDF Range, Annulus Vanishing, and Compact Support -/

section RadialCdfProperties

/-- Every value in `[0, 1)` lies in the range of `ρ ↦ pksRadialCdf n₀ z ρ` on `[0, ∞)`. -/
theorem pksRadialCdf_Ico_subset_range {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Set.Ico (0 : ℝ) 1 ⊆ Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1) := by
  intro m hm
  rcases eq_or_lt_of_le hm.1 with rfl | hm0
  · exact ⟨⟨0, le_rfl⟩, pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl⟩
  · have hq_pos := pksRadialQuantile_pos hn₀_int hM z hm0 hm.2
    exact ⟨⟨pksRadialQuantile n₀ z m, hq_pos.le⟩,
      pksRadialCdf_pksRadialQuantile hn₀_int hM z hm0 hm.2⟩

/-- **Range dichotomy for the radial CDF:** for integrable a.e. nonnegative `n₀` of positive
mass `M`, the range of `ρ ↦ pksRadialCdf n₀ z ρ` on `[0, ∞)` is either `[0, 1)` or `[0, 1]`. -/
theorem range_pksRadialCdf_eq_Ico_or_Icc {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1) = Set.Ico 0 1 ∨
      Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1) = Set.Icc 0 1 := by
  have hIco : Set.Ico (0 : ℝ) 1 ⊆
      Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1) :=
    pksRadialCdf_Ico_subset_range hn₀_int hM z
  have hIcc : Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1) ⊆
      Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨ρ, rfl⟩
    exact ⟨pksRadialCdf_nonneg hn₀_nn z ρ.1, pksRadialCdf_le_one hn₀_int hn₀_nn hM z ρ.1⟩
  by_cases h1 : (1 : ℝ) ∈ Set.range (fun ρ : Set.Ici (0 : ℝ) ↦ pksRadialCdf n₀ z ρ.1)
  · right
    refine Subset.antisymm hIcc fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact h1
    · exact hIco ⟨hy.1, hlt⟩
  · left
    refine Subset.antisymm (fun y hy ↦ ?_) hIco
    have hyIcc := hIcc hy
    exact ⟨hyIcc.1, lt_of_le_of_ne hyIcc.2 fun heq ↦ h1 (heq ▸ hy)⟩

/-- If `pksRadialCdf n₀ z` is constant between `ρ₁ ≤ ρ₂`, then `n₀ = 0` a.e. on the annulus
`Metric.ball z ρ₂ \ Metric.ball z ρ₁`. -/
theorem ae_eq_zero_annulus_of_pksRadialCdf_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2))
    {ρ₁ ρ₂ : ℝ} (h₁₂ : ρ₁ ≤ ρ₂) (heq : pksRadialCdf n₀ z ρ₁ = pksRadialCdf n₀ z ρ₂) :
    ∀ᵐ x ∂volume, x ∈ Metric.ball z ρ₂ \ Metric.ball z ρ₁ → n₀ x = 0 := by
  have hmass_eq : pksDiskMass n₀ z ρ₁ = pksDiskMass n₀ z ρ₂ := by
    rw [pksRadialCdf_def, pksRadialCdf_def, div_eq_div_iff hM.ne' hM.ne'] at heq
    exact mul_right_cancel₀ hM.ne' heq
  have hdiff_zero : ∫ x in Metric.ball z ρ₂ \ Metric.ball z ρ₁, n₀ x = 0 := by
    have hsplit : pksDiskMass n₀ z ρ₂ =
        pksDiskMass n₀ z ρ₁ + ∫ x in Metric.ball z ρ₂ \ Metric.ball z ρ₁, n₀ x := by
      rw [pksDiskMass_def, pksDiskMass_def]
      have hsub : Metric.ball z ρ₁ ⊆ Metric.ball z ρ₂ := Metric.ball_subset_ball h₁₂
      have hdisj : Disjoint (Metric.ball z ρ₁) (Metric.ball z ρ₂ \ Metric.ball z ρ₁) :=
        disjoint_sdiff_self_right
      have hunion :
          Metric.ball z ρ₁ ∪ (Metric.ball z ρ₂ \ Metric.ball z ρ₁) = Metric.ball z ρ₂ :=
        Set.union_sdiff_cancel hsub
      have hu := setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
        hn₀_int.integrableOn hn₀_int.integrableOn
      rwa [hunion] at hu
    linarith
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn₀_nn)
    hn₀_int.integrableOn).mp hdiff_zero
  exact (ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).mp hae

/-- If `pksRadialCdf n₀ z` is strictly increasing on `[0, ∞)`, it never attains `1`. -/
theorem pksRadialCdf_lt_one_of_strictMonoOn {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z : EuclideanSpace ℝ (Fin 2)}
    (hstrict : StrictMonoOn (pksRadialCdf n₀ z) (Set.Ici 0)) (ρ : ℝ) :
    pksRadialCdf n₀ z ρ < 1 := by
  rcases lt_or_ge ρ 0 with hneg | hnn
  · rw [pksRadialCdf_eq_zero_of_nonpos n₀ z hneg.le]; exact zero_lt_one
  · refine lt_of_lt_of_le (hstrict hnn (show (0 : ℝ) ≤ ρ + 1 by linarith) (lt_add_one ρ)) ?_
    exact pksRadialCdf_le_one hn₀_int hn₀_nn hM z (ρ + 1)

/-- If `pksRadialCdf n₀ z` is strictly increasing on `[0, ∞)`, `pksRadialQuantile` is a true
left-inverse on `(0, ∞)`. -/
theorem pksRadialQuantile_pksRadialCdf_of_strictMonoOn {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z : EuclideanSpace ℝ (Fin 2)}
    (hstrict : StrictMonoOn (pksRadialCdf n₀ z) (Set.Ici 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    pksRadialQuantile n₀ z (pksRadialCdf n₀ z ρ) = ρ := by
  have hm0 : 0 < pksRadialCdf n₀ z ρ := by
    rw [← pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl]
    exact hstrict (le_refl 0) hρ.le hρ
  have hm1 : pksRadialCdf n₀ z ρ < 1 :=
    pksRadialCdf_lt_one_of_strictMonoOn hn₀_int hn₀_nn hM hstrict ρ
  have hq_pos := pksRadialQuantile_pos hn₀_int hM z hm0 hm1
  exact hstrict.injOn hq_pos.le hρ.le (pksRadialCdf_pksRadialQuantile hn₀_int hM z hm0 hm1)

/-- `pksRadialCdf n₀ z` attains `1` at a positive finite radius if and only if `n₀` vanishes a.e.
outside some closed disk centered at `z`. -/
theorem pksRadialCdf_compact_support_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    {ρ : ℝ | 0 < ρ ∧ 1 ≤ pksRadialCdf n₀ z ρ}.Nonempty ↔
      ∃ ρ₀ > 0, ∀ᵐ x ∂volume, x ∉ Metric.closedBall z ρ₀ → n₀ x = 0 := by
  constructor
  · rintro ⟨ρ₀, hρ₀_pos, hρ₀_le⟩
    have hρ₀_eq : pksRadialCdf n₀ z ρ₀ = 1 :=
      le_antisymm (pksRadialCdf_le_one hn₀_int hn₀_nn hM z ρ₀) hρ₀_le
    refine ⟨ρ₀, hρ₀_pos, ?_⟩
    have hcompl_zero : ∫ x in (Metric.ball z ρ₀)ᶜ, n₀ x = 0 := by
      have hsplit := integral_add_compl (s := Metric.ball z ρ₀) measurableSet_ball hn₀_int
      have hball_eq :
          ∫ x in Metric.ball z ρ₀, n₀ x = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
        rw [← pksDiskMass_def, ← div_eq_one_iff_eq hM.ne', ← pksRadialCdf_def, hρ₀_eq]
      linarith
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn₀_nn)
      hn₀_int.integrableOn).mp hcompl_zero
    filter_upwards [(ae_restrict_iff' measurableSet_ball.compl).mp hae] with x hx hnc
    exact hx (fun hb ↦ hnc (Metric.ball_subset_closedBall hb))
  · rintro ⟨ρ₀, hρ₀_pos, hsupp⟩
    refine ⟨ρ₀ + 1, by linarith, ?_⟩
    have hball_eq : pksDiskMass n₀ z (ρ₀ + 1) = ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
      rw [pksDiskMass_def]
      have hcompl : ∫ x in (Metric.ball z (ρ₀ + 1))ᶜ, n₀ x = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hsupp] with x hx hnb
        refine hx fun hcb ↦ hnb ?_
        rw [Metric.mem_closedBall] at hcb
        rw [Metric.mem_ball]
        linarith
      have hsplit := integral_add_compl (s := Metric.ball z (ρ₀ + 1)) measurableSet_ball hn₀_int
      linarith
    rw [pksRadialCdf_def, hball_eq, div_self hM.ne']

end RadialCdfProperties

end Papers.arxiv_2306_07076

end
