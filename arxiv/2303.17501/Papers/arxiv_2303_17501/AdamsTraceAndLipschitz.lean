module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17501.PotentialsAndSingularIntegrals
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure
import PaperLib.Analysis.MumfordShah.Dirichlet
import TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adams's Trace Theorem, Adjoint Riesz Bounds, and Planar Lipschitz Frontier Growth

This module develops Adams's trace theorem for the first-order planar Riesz potential, its adjoint
boundedness into planar Lebesgue spaces, and the Ahlfors `1`-upper regularity of surface measure on
bounded planar Lipschitz domains for Brown's note *An estimate arising in scattering theory*
(`arXiv:2303.17501v1`).

## Main declarations

* `Papers.arxiv_2303_17501.adams_rieszPotential_one_trace_eLpNorm_le`: Adams's trace theorem
  for `TauCeti.rieszPotential volume 1 : L^{\tilde p}(ℂ) → L^r(μ)` whenever `μ` is an `SFinite`
  Borel measure on `ℂ` satisfying `μ(ball x ρ) ≤ M ρ^s` (`1 ≤ s`), `1 < p_tilde < 2`, and
  `r = s * p_tilde / (2 - p_tilde)`.
* `Papers.arxiv_2303_17501.planarLipschitzBoundaryMeasure`: planar arclength measure `μHE[1]`
  restricted to `frontier Ω` (`∂Ω ⊆ ℂ`).
* `Papers.arxiv_2303_17501.planarLipschitzBoundaryMeasure_ball_le`: finiteness and Ahlfors
  `1`-upper ball growth `planarLipschitzBoundaryMeasure Ω (ball x ρ) ≤ M ρ` for any bounded planar
  Lipschitz domain `Ω ⊆ ℂ`.
* `Papers.arxiv_2303_17501.planarLipschitzBoundary_rieszPotential_eLpNorm_le`: boundedness of
  the Riesz potential `I_1 : L^{\tilde p}(ℂ) → L^r(∂Ω, dσ)` for `r = p_tilde / (2 - p_tilde)`.
* `Papers.arxiv_2303_17501.dual_rieszPotential_measure_eLpNorm_le`: adjoint Riesz potential
  bound `L^{r'}(μ) → L^{\tilde p'}(ℂ)` proved by Tonelli–Hölder duality.

## Source correspondence

* Adams's trace theorem (D. R. Adams, *A note on Riesz potentials*, Duke Math. J. **42** (1975),
  765–778) cited in Section 1 (`arXiv:2303.17501v1`, equation (4)):
  `adams_rieszPotential_one_trace_eLpNorm_le` and
  `planarLipschitzBoundary_rieszPotential_eLpNorm_le`.
* Adjoint / dual Riesz potential bound `L^{r'}(∂Ω) → L^{\tilde p'}(ℂ)` used in equations (5)–(6)
  of Section 1: `dual_rieszPotential_measure_eLpNorm_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17501

open MeasureTheory Metric Set Filter Complex TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Adams's trace theorem `L^{\tilde p}(ℂ) → L^r(μ)` -/

/-- Exterior tail bound for `I_1 g` outside `ball x R`: for `1 < p < 2` and `R > 0`,
`∫⁻_{y ∉ ball x R} ‖x - y‖ₑ⁻¹ * ‖g y‖ₑ dy ≤ C_tail * R ^ (1 - 2 / p) * (∫⁻ ‖g‖ₑ^p) ^ (1 / p)`
by Hölder's inequality on `(ball x R)ᶜ` and polar integration of `‖x - y‖ ^ (-p')`. -/
private lemma setLIntegral_compl_ball_rieszKernel_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ {g : ℂ → ℂ}, AEMeasurable g volume → ∀ (x : ℂ) {R : ℝ},
      0 < R →
      ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume ≤
        ENNReal.ofReal (C_tail * R ^ (1 - 2 / p)) *
          (∫⁻ y : ℂ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  let p' : ℝ := p / (p - 1)
  have hp'_gt2 : 2 < p' := by
    dsimp [p']
    rw [lt_div_iff₀ hp1_sub]
    linarith
  have hp'_pos : 0 < p' := by positivity
  have hp'_sub2 : 0 < p' - 2 := sub_pos.mpr hp'_gt2
  have hp_conj : Real.HolderConjugate p' p := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp [p']
    field_simp [hp_pos.ne', hp1_sub.ne']
    ring
  -- Sum dyadic shells `ball x (2 * (R * 2^n)) \ ball x (R * 2^n)` for `n : ℕ` to avoid needing
  -- any special polar integral lemma on `(ball x R)ᶜ`!
  -- Wait: on `ball x (2 * r) \ ball x r` (`r = R * 2^n`), `‖x - y‖ ≥ r`, so
  -- `‖x - y‖ₑ ^ (-p') ≤ r ^ (-p')`, and `volume (ball x (2 * r)) = π * (2 * r)^2 = 4 π r^2`!
  -- Summing `4 π (R * 2^n)^(2 - p') = 4 π R^(2 - p') * ∑_{n ≥ 0} (2^(2 - p'))^n` is 10 lines!!
  let ρ_geo : ℝ := 2 ^ (2 - p')
  have hρ_pos : 0 < ρ_geo := by positivity
  have hρ_lt1 : ρ_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_ker : ℝ := 4 * Real.pi / (1 - ρ_geo)
  have hC_ker_pos : 0 < C_ker := div_pos (by positivity) (sub_pos.mpr hρ_lt1)
  refine ⟨C_ker ^ (1 / p'), by positivity, fun {g} hg x {R} hR ↦ ?_⟩
  have hk_meas : AEMeasurable (fun y : ℂ ↦ ‖x - y‖ₑ ^ (-1 : ℝ))
      (volume.restrict (ball x R)ᶜ) :=
    ((by fun_prop : Measurable fun y : ℂ ↦ ‖x - y‖ₑ ^ (-1 : ℝ))).aemeasurable
  have hg_meas : AEMeasurable (fun y : ℂ ↦ ‖g y‖ₑ) (volume.restrict (ball x R)ᶜ) :=
    hg.eNorm.restrict
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball x R)ᶜ)
    hp_conj hk_meas hg_meas
  have hker_int : ∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume ≤
      ENNReal.ofReal (C_ker * R ^ (2 - p')) := by
    have hcov : (ball x R)ᶜ ⊆ ⋃ n : ℕ, ball x (2 * (R * 2 ^ n)) \ ball x (R * 2 ^ n) := by
      intro y hy
      rw [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] at hy
      have hdiv : 1 ≤ ‖x - y‖ / R := (one_le_div hR).mpr hy
      -- Pick smallest `n : ℕ` with `‖x - y‖ / R < 2 ^ (n + 1)`.
      have hex : ∃ n : ℕ, ‖x - y‖ / R < 2 ^ (n + 1) := by
        obtain ⟨k, hk⟩ := exists_nat_gt (‖x - y‖ / R)
        exact ⟨k, hk.trans_le (by
          have : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
            exact_mod_cast (Nat.lt_succ_self k).trans_le (Nat.lt_two_pow_self).le
          exact this.le)⟩
      classical
      let n := Nat.find hex
      have hn_lt : ‖x - y‖ / R < 2 ^ (n + 1) := Nat.find_spec hex
      have hn_ge : (2 : ℝ) ^ n ≤ ‖x - y‖ / R := by
        rcases eq_or_ne n 0 with hn0 | hn0
        · rw [hn0, pow_zero]; exact hdiv
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          have hnot := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
          rw [not_lt] at hnot
          rwa [hm]
      rw [mem_iUnion]
      refine ⟨n, ?_, ?_⟩
      · rw [mem_ball, dist_comm, dist_eq_norm]
        have h1 : ‖x - y‖ < 2 ^ (n + 1) * R := (div_lt_iff₀ hR).mp hn_lt
        have h2 : (2 : ℝ) ^ (n + 1) * R = 2 * (R * 2 ^ n) := by rw [pow_succ]; ring
        linarith
      · rw [mem_ball, dist_comm, dist_eq_norm, not_lt]
        have := (le_div_iff₀ hR).mp hn_ge
        linarith
    calc ∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume
      _ ≤ ∫⁻ y in ⋃ n : ℕ, ball x (2 * (R * 2 ^ n)) \ ball x (R * 2 ^ n),
            (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume := lintegral_mono_set hcov
      _ ≤ ∑' n : ℕ, ∫⁻ y in ball x (2 * (R * 2 ^ n)) \ ball x (R * 2 ^ n),
            (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * Real.pi * R ^ (2 - p') * ρ_geo ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          let rn : ℝ := R * 2 ^ n
          have hrn : 0 < rn := by positivity
          have hpt : ∀ y ∈ ball x (2 * rn) \ ball x rn,
              (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ≤ ENNReal.ofReal (rn ^ (-p')) := by
            intro y hy
            have hy_ge : rn ≤ ‖x - y‖ := by
              have h := hy.2
              rwa [mem_ball, dist_comm, dist_eq_norm, not_lt] at h
            have hxy_pos : 0 < ‖x - y‖ := hrn.trans_le hy_ge
            rw [← ENNReal.rpow_mul, neg_one_mul, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_pos hxy_pos]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hrn hy_ge (by linarith))
          calc ∫⁻ y in ball x (2 * rn) \ ball x rn, (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume
            _ ≤ ∫⁻ _ in ball x (2 * rn) \ ball x rn, ENNReal.ofReal (rn ^ (-p')) ∂volume :=
                setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
            _ = ENNReal.ofReal (rn ^ (-p')) * volume (ball x (2 * rn) \ ball x rn) := by
                rw [setLIntegral_const]
            _ ≤ ENNReal.ofReal (rn ^ (-p')) * volume (ball x (2 * rn)) :=
                mul_le_mul_right (measure_mono sdiff_subset) _
            _ = ENNReal.ofReal (4 * Real.pi * R ^ (2 - p') * ρ_geo ^ n) := by
                rw [Complex.volume_ball x (2 * rn), ← ENNReal.ofReal_coe_nnreal,
                  NNReal.coe_real_pi, ← ENNReal.ofReal_pow (by positivity),
                  ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have h1 : rn ^ (-p') * ((2 * rn) ^ 2 * Real.pi) =
                    4 * Real.pi * rn ^ (2 - p') := by
                  have h2 : (2 * rn) ^ 2 = 4 * rn ^ (2 : ℝ) := by
                    rw [Real.rpow_two]; ring
                  rw [h2]
                  calc rn ^ (-p') * (4 * rn ^ (2 : ℝ) * Real.pi)
                    _ = 4 * Real.pi * (rn ^ (2 : ℝ) * rn ^ (-p')) := by ring
                    _ = 4 * Real.pi * rn ^ (2 - p') := by
                        rw [← Real.rpow_add hrn, sub_eq_add_neg]
                rw [h1]
                dsimp [rn, ρ_geo]
                rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_natCast (2 : ℝ),
                  ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ), Real.rpow_mul zero_le_two,
                  Real.rpow_natCast]
                ring
      _ = ENNReal.ofReal (C_ker * R ^ (2 - p')) := by
          have hc_nonneg : 0 ≤ 4 * Real.pi * R ^ (2 - p') := by positivity
          simp_rw [ENNReal.ofReal_mul hc_nonneg, ENNReal.tsum_mul_left,
            ENNReal.ofReal_pow hρ_pos.le, ENNReal.tsum_geometric]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ_pos.le,
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hρ_lt1),
            ← ENNReal.ofReal_mul hc_nonneg]
          congr 1
          dsimp [C_ker]
          ring
  have hexp_eq : (2 - p') * (1 / p') = 1 - 2 / p := by
    dsimp [p']
    field_simp [hp_pos.ne', hp1_sub.ne']
    ring
  calc ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume
    _ ≤ (∫⁻ y in (ball x R)ᶜ, (‖x - y‖ₑ ^ (-1 : ℝ)) ^ p' ∂volume) ^ (1 / p') *
          (∫⁻ y in (ball x R)ᶜ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) := hholder
    _ ≤ (ENNReal.ofReal (C_ker * R ^ (2 - p'))) ^ (1 / p') *
          (∫⁻ y : ℂ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) :=
        mul_le_mul (ENNReal.rpow_le_rpow hker_int (by positivity))
          (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity))
          zero_le zero_le
    _ = ENNReal.ofReal (C_ker ^ (1 / p') * R ^ (1 - 2 / p)) *
          (∫⁻ y : ℂ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow hC_ker_pos.le (by positivity), ← Real.rpow_mul hR.le, hexp_eq]

/-- Dyadic near-ball shell bound for `I_1 g` inside `ball x R`: if `α > 1`, `K > 0`, and every
dyadic sub-ball `ball x (R / 2^k)` (`k : ℕ`) satisfies
`∫⁻_{ball x (R / 2^k)} ‖g y‖ₑ ≤ K * (R / 2^k)^α`, then
`∫⁻_{ball x R} ‖x - y‖ₑ⁻¹ * ‖g y‖ₑ ≤ (2 / (1 - 2^(1 - α))) * K * R^(α - 1)`. -/
private lemma setLIntegral_ball_rieszKernel_le_of_dyadic_bound {g : ℂ → ℂ} {x : ℂ} {R α K : ℝ}
    (hR : 0 < R) (hα : 1 < α) (hK : 0 ≤ K)
    (hdyadic : ∀ k : ℕ,
      ∫⁻ y in ball x (R / 2 ^ k), ‖g y‖ₑ ∂volume ≤ ENNReal.ofReal (K * (R / 2 ^ k) ^ α)) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume ≤
      ENNReal.ofReal (2 / (1 - 2 ^ (1 - α)) * K * R ^ (α - 1)) := by
  let q_geo : ℝ := 2 ^ (1 - α)
  have hq_pos : 0 < q_geo := by positivity
  have hq_lt1 : q_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hcov : ball x R \ {x} ⊆
      ⋃ k : ℕ, ball x (R / 2 ^ k) \ ball x (R / 2 ^ (k + 1)) := by
    intro y ⟨hyR, hyx⟩
    rw [mem_ball, dist_comm, dist_eq_norm] at hyR
    rw [mem_singleton_iff] at hyx
    have hy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hdiv_gt1 : 1 < R / ‖x - y‖ := (one_lt_div hy_pos).mpr hyR
    have hex : ∃ k : ℕ, R / ‖x - y‖ ≤ 2 ^ (k + 1) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖x - y‖)
      exact ⟨m, hm.le.trans (by
        have : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast (Nat.lt_succ_self m).trans_le (Nat.lt_two_pow_self).le
        exact this.le)⟩
    classical
    let k := Nat.find hex
    have hk_le : R / ‖x - y‖ ≤ 2 ^ (k + 1) := Nat.find_spec hex
    have hk_gt : (2 : ℝ) ^ k < R / ‖x - y‖ := by
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, pow_zero]; exact hdiv_gt1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hnot := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
        rw [not_le] at hnot
        rwa [hm]
    rw [mem_iUnion]
    refine ⟨k, ?_, ?_⟩
    · rw [mem_ball, dist_comm, dist_eq_norm]
      have h1 : (2 : ℝ) ^ k * ‖x - y‖ < R := (lt_div_iff₀ hy_pos).mp hk_gt
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    · rw [mem_ball, dist_comm, dist_eq_norm, not_lt]
      have h2 : R ≤ (2 : ℝ) ^ (k + 1) * ‖x - y‖ := (div_le_iff₀ hy_pos).mp hk_le
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hrestrict_eq : volume.restrict (ball x R) = volume.restrict (ball x R \ {x}) := by
    refine Measure.restrict_congr_set ?_
    exact sdiff_null_ae_eq_self (measure_singleton x) |>.symm
  rw [hrestrict_eq]
  calc ∫⁻ y in ball x R \ {x}, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume
    _ ≤ ∫⁻ y in ⋃ k : ℕ, ball x (R / 2 ^ k) \ ball x (R / 2 ^ (k + 1)),
          ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ y in ball x (R / 2 ^ k) \ ball x (R / 2 ^ (k + 1)),
          ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * K * R ^ (α - 1)) * q_geo ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        let rk1 : ℝ := R / 2 ^ (k + 1)
        have hrk1 : 0 < rk1 := by positivity
        have hpt : ∀ y ∈ ball x (R / 2 ^ k) \ ball x rk1,
            ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ≤ ENNReal.ofReal rk1⁻¹ * ‖g y‖ₑ := by
          intro y hy
          have hy_ge : rk1 ≤ ‖x - y‖ := by
            have h := hy.2
            rwa [mem_ball, dist_comm, dist_eq_norm, not_lt] at h
          have hxy_pos : 0 < ‖x - y‖ := hrk1.trans_le hy_ge
          gcongr
          rw [ENNReal.rpow_neg_one, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hxy_pos]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ hrk1 hy_ge)
        calc ∫⁻ y in ball x (R / 2 ^ k) \ ball x rk1, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume
          _ ≤ ∫⁻ y in ball x (R / 2 ^ k) \ ball x rk1,
                ENNReal.ofReal rk1⁻¹ * ‖g y‖ₑ ∂volume :=
              setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
          _ ≤ ∫⁻ y in ball x (R / 2 ^ k), ENNReal.ofReal rk1⁻¹ * ‖g y‖ₑ ∂volume :=
              lintegral_mono_set sdiff_subset
          _ = ENNReal.ofReal rk1⁻¹ * ∫⁻ y in ball x (R / 2 ^ k), ‖g y‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal rk1⁻¹ * ENNReal.ofReal (K * (R / 2 ^ k) ^ α) :=
              mul_le_mul_right (hdyadic k) _
          _ = ENNReal.ofReal ((2 * K * R ^ (α - 1)) * q_geo ^ k) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hrk1_inv : rk1⁻¹ = 2 * 2 ^ k * R⁻¹ := by
                dsimp [rk1]
                rw [inv_div, pow_succ]
                ring
              rw [hrk1_inv, Real.div_rpow hR.le (by positivity)]
              have hpowR : R⁻¹ * R ^ α = R ^ (α - 1) := by
                rw [← Real.rpow_neg_one R, ← Real.rpow_add hR]
                congr 1; ring
              have hpow2 : (2 : ℝ) ^ k / ((2 : ℝ) ^ k) ^ α = q_geo ^ k := by
                dsimp [q_geo]
                rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity),
                  ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_add zero_lt_two,
                  show (k : ℝ) + (k : ℝ) * -α = (1 - α) * (k : ℝ) by ring,
                  Real.rpow_mul zero_le_two, Real.rpow_natCast]
              calc 2 * (2 : ℝ) ^ k * R⁻¹ * (K * (R ^ α / ((2 : ℝ) ^ k) ^ α))
                _ = 2 * K * (R⁻¹ * R ^ α) * ((2 : ℝ) ^ k / ((2 : ℝ) ^ k) ^ α) := by ring
                _ = 2 * K * R ^ (α - 1) * q_geo ^ k := by rw [hpowR, hpow2]
    _ = ENNReal.ofReal (2 / (1 - q_geo) * K * R ^ (α - 1)) := by
        have hc_nonneg : 0 ≤ 2 * K * R ^ (α - 1) := by positivity
        simp_rw [ENNReal.ofReal_mul hc_nonneg, ENNReal.tsum_mul_left,
          ENNReal.ofReal_pow hq_pos.le, ENNReal.tsum_geometric]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq_pos.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1),
          ← ENNReal.ofReal_mul hc_nonneg]
        congr 1; ring

/-- Weak-type `(p, q)` endpoint of Adams's trace theorem for `I_1 = TauCeti.rieszPotential volume 1`
under `μ (ball x ρ) ≤ M ρ^s` (`2 - p < s`, `1 < p < 2`, `q = s * p / (2 - p)`):
`r^q * μ {x | r < I_1 g x} ≤ A * (∫⁻ y, ‖g y‖ₑ ^ p) ^ (q / p)` for every `AEMeasurable` `g : ℂ → ℂ`
and every `r : ℝ≥0∞`. -/
private lemma adams_rieszPotential_one_weak_type {μ : Measure ℂ}
    {s M p : ℝ} (hs_gt : 2 - p < s) (hM : 0 ≤ M)
    (hgrowth : ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ → μ (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ s))
    (hp1 : 1 < p) (hp2 : p < 2) :
    let q : ℝ := s * p / (2 - p)
    ∃ A : ℝ≥0∞, A ≠ (∞ : ℝ≥0∞) ∧ ∀ (g : ℂ → ℂ), AEMeasurable g volume → ∀ r : ℝ≥0∞,
      r ^ q * μ {x : ℂ | r < TauCeti.rieszPotential volume 1 g x} ≤
        A * (∫⁻ y : ℂ, ‖g y‖ₑ ^ p ∂volume) ^ (q / p) := by
  intro q
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  have hs : 0 < s := h2p.trans hs_gt
  have hsp2 : 0 < s + p - 2 := by linarith
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hqp_pos : 0 < q / p := div_pos hq_pos hp_pos
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  let p' : ℝ := p / (p - 1)
  have hp_conj : Real.HolderConjugate p p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp [p']; field_simp [hp_pos.ne', hp1_sub.ne']; ring
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := setLIntegral_compl_ball_rieszKernel_le hp1 hp2
  let α : ℝ := s / p + 2 - 2 / p
  have hα_sub1 : α - 1 = (s + p - 2) / p := by dsimp [α]; field_simp [hp_pos.ne']; ring
  have hα_gt1 : 1 < α := by linarith [div_pos hsp2 hp_pos]
  have h1_lt_2α : 2 ^ (1 - α) < (1 : ℝ) :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let c₀ : ℝ := (1 - 2 ^ (1 - α)) / 4
  have hc₀_pos : 0 < c₀ := div_pos (sub_pos.mpr h1_lt_2α) (by norm_num)
  let M' : ℝ := M + 1
  have hM'_pos : 0 < M' := by positivity
  let β : ℝ := p * (s + p - 2) / (2 - p)
  let A_real : ℝ := M' * 5 ^ s * Real.pi ^ (p - 1) * c₀ ^ (-p) * (2 * C_tail) ^ β
  have hA_pos : 0 < A_real := by positivity
  refine ⟨ENNReal.ofReal A_real, ENNReal.ofReal_ne_top, fun g hg r ↦ ?_⟩
  set N : ℝ≥0∞ := ∫⁻ y : ℂ, ‖g y‖ₑ ^ p ∂volume
  -- Handle boundary cases `r = 0`, `r = ∞`, `N = 0`, `N = ∞`.
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [ENNReal.zero_rpow_of_pos hq_pos]
  rcases eq_or_ne N (∞ : ℝ≥0∞) with hN_top | hN_fin
  · rw [hN_top, ENNReal.top_rpow_of_pos hqp_pos,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA_pos).ne']
    exact le_top
  rcases eq_or_ne N 0 with hN0 | hN_pos
  · -- If `N = 0`, `‖g y‖ₑ ^ p = 0` a.e., so `‖g y‖ₑ = 0` a.e. and `I_1 g = 0` everywhere!
    have hg0 : ∀ᵐ y : ℂ ∂volume, ‖g y‖ₑ = 0 := by
      have hae0 := (lintegral_eq_zero_iff' (hg.eNorm.pow_const p)).mp hN0
      filter_upwards [hae0] with y hy
      by_contra hne
      exact absurd hy (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) ENNReal.coe_ne_top).ne'
    have hI0 : ∀ x : ℂ, TauCeti.rieszPotential volume 1 g x = 0 := fun x ↦ by
      rw [TauCeti.rieszPotential_def]
      exact (lintegral_congr_ae (hg0.mono fun y hy ↦ by rw [hy, mul_zero])).trans
        lintegral_zero
    have hempty : {x : ℂ | r < TauCeti.rieszPotential volume 1 g x} = ∅ := by
      ext x; simp [hI0 x]
    simp [hempty]
  rcases eq_or_ne r (∞ : ℝ≥0∞) with rfl | hr_top
  · simp
  -- Main case: `0 < r < ∞` and `0 < N < ∞`.
  let t : ℝ := r.toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos hr0 hr_top
  have hr_eq : r = ENNReal.ofReal t := (ENNReal.ofReal_toReal hr_top).symm
  let n_val : ℝ := N.toReal
  have hn_pos : 0 < n_val := ENNReal.toReal_pos hN_pos hN_fin
  have hN_eq : N = ENNReal.ofReal n_val := (ENNReal.ofReal_toReal hN_fin).symm
  -- Hedberg cutoff radius `R := (2 * C_tail * n_val ^ (1 / p) / t) ^ (p / (2 - p)) > 0`.
  let R : ℝ := (2 * C_tail * n_val ^ (1 / p) / t) ^ (p / (2 - p))
  have hR_pos : 0 < R := by positivity
  have htail_eq : C_tail * R ^ (1 - 2 / p) * n_val ^ (1 / p) = t / 2 := by
    have hexp : (p / (2 - p)) * (1 - 2 / p) = -1 := by
      field_simp [hp_pos.ne', h2p.ne']; ring
    dsimp [R]
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one]
    field_simp [hC_tail_pos.ne', ht_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / p)).ne']
  -- Near-shell amplitude `K_amp := c₀ * t * R ^ (1 - α) > 0`.
  let K_amp : ℝ := c₀ * t * R ^ (1 - α)
  have hK_amp_pos : 0 < K_amp := by positivity
  -- Every `x ∈ S := {x | r < I_1 g x}` has some dyadic radius `r_x = R / 2^k ∈ (0, R]` with
  -- `K_amp * r_x ^ α < ∫⁻_{ball x r_x} ‖g y‖ₑ`.
  let S : Set ℂ := {x : ℂ | r < TauCeti.rieszPotential volume 1 g x}
  have hS_ball : ∀ x ∈ S, ∃ ρ ∈ Ioc 0 R,
      ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹) *
        μ (closedBall x (4 * ρ)) ≤ ∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume := by
    intro x hx
    -- Step A: Find `k : ℕ` violating the dyadic bound `K_amp * (R / 2^k)^α`.
    have hnot_all : ¬ ∀ k : ℕ, ∫⁻ y in ball x (R / 2 ^ k), ‖g y‖ₑ ∂volume ≤
        ENNReal.ofReal (K_amp * (R / 2 ^ k) ^ α) := by
      intro hall
      have hnear :=
        setLIntegral_ball_rieszKernel_le_of_dyadic_bound hR_pos hα_gt1 hK_amp_pos.le hall
      have hnear_val : 2 / (1 - 2 ^ (1 - α)) * K_amp * R ^ (α - 1) = t / 2 := by
        dsimp [K_amp, c₀]
        have hR_cancel : R ^ (1 - α) * R ^ (α - 1) = 1 := by
          rw [← Real.rpow_add hR_pos]; norm_num
        calc 2 / (1 - 2 ^ (1 - α)) * ((1 - 2 ^ (1 - α)) / 4 * t * R ^ (1 - α)) * R ^ (α - 1)
          _ = (2 / (1 - 2 ^ (1 - α)) * ((1 - 2 ^ (1 - α)) / 4)) * t *
                (R ^ (1 - α) * R ^ (α - 1)) := by ring
          _ = t / 2 := by
              rw [hR_cancel, mul_one]
              field_simp [(sub_pos.mpr h1_lt_2α).ne']
              ring
      rw [hnear_val] at hnear
      have hfar : ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (-1 : ℝ) * ‖g y‖ₑ ∂volume ≤
          ENNReal.ofReal (C_tail * R ^ (1 - 2 / p)) * N ^ (1 / p) := htail hg x hR_pos
      rw [hN_eq, ENNReal.ofReal_rpow_of_pos hn_pos,
        ← ENNReal.ofReal_mul (by positivity), htail_eq] at hfar
      have hsplit : TauCeti.rieszPotential volume 1 g x ≤
          ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
        rw [TauCeti.rieszPotential_def, Complex.finrank_real_complex,
          show (1 : ℝ) - (2 : ℕ) = -1 by norm_num,
          ← lintegral_add_compl _ measurableSet_ball]
        exact add_le_add hnear hfar
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← hr_eq] at hsplit
      exact not_lt_of_ge hsplit hx
    push Not at hnot_all
    obtain ⟨k, hk⟩ := hnot_all
    let ρ : ℝ := R / 2 ^ k
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le : ρ ≤ R := div_le_self hR_pos.le (one_le_pow₀ (by norm_num))
    refine ⟨ρ, ⟨hρ_pos, hρ_le⟩, ?_⟩
    -- Step B: Apply Hölder on `ball x ρ`.
    have hholder_B : ∫⁻ y in ball x ρ, ‖g y‖ₑ ∂volume ≤
        (volume (ball x ρ)) ^ (1 / p') * (∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball x ρ)) hp_conj.symm
        (f := fun _ : ℂ ↦ (1 : ℝ≥0∞)) aemeasurable_const (hg.eNorm.restrict)
      simpa [one_mul, ENNReal.one_rpow] using h1
    have hvol_B : (volume (ball x ρ)) ^ (1 / p') =
        ENNReal.ofReal ((Real.pi * ρ ^ 2) ^ (1 - 1 / p)) := by
      have h1p' : 1 / p' = 1 - 1 / p := by
        dsimp [p']; field_simp [hp_pos.ne', hp1_sub.ne']
      rw [h1p', Complex.volume_ball x ρ, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_pow hρ_pos.le, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1; rw [mul_comm]
    have hlt_prod : ENNReal.ofReal (K_amp * ρ ^ α) ≤
        ENNReal.ofReal ((Real.pi * ρ ^ 2) ^ (1 - 1 / p)) *
          (∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume) ^ (1 / p) :=
      hk.le.trans (hvol_B ▸ hholder_B)
    -- Raise both sides to power `p > 0`!
    have hrpow_p := ENNReal.rpow_le_rpow hlt_prod hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hrpow_p
    -- Simplify real powers: `(K_amp * ρ^α)^p = K_amp^p * ρ^(s + 2p - 2)` and
    -- `((π * ρ^2)^(1 - 1/p))^p = π^(p - 1) * ρ^(2p - 2)`.
    have hlhs_pow : (K_amp * ρ ^ α) ^ p = K_amp ^ p * ρ ^ (s + 2 * p - 2) := by
      rw [Real.mul_rpow hK_amp_pos.le (by positivity), ← Real.rpow_mul hρ_pos.le]
      congr 2; dsimp [α]; field_simp [hp_pos.ne']
    have hrhs_pow : ((Real.pi * ρ ^ 2) ^ (1 - 1 / p)) ^ p =
        Real.pi ^ (p - 1) * ρ ^ (2 * p - 2) := by
      rw [← Real.rpow_mul (by positivity)]
      have hexp : (1 - 1 / p) * p = p - 1 := by field_simp [hp_pos.ne']
      rw [hexp, Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast ρ 2,
        ← Real.rpow_mul hρ_pos.le]
      congr 1; congr 1; ring
    rw [hlhs_pow, hrhs_pow] at hrpow_p
    -- Multiply both sides by `ENNReal.ofReal (Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2)))`:
    have hρ_s_le : ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * ρ ^ s) ≤
        ∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume := by
      have hmul := mul_le_mul_right hrpow_p
        (ENNReal.ofReal (Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2))))
      have hl : ENNReal.ofReal (Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2))) *
          ENNReal.ofReal (K_amp ^ p * ρ ^ (s + 2 * p - 2)) =
          ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * ρ ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hρ_comb : ρ ^ (-(2 * p - 2)) * ρ ^ (s + 2 * p - 2) = ρ ^ s := by
          rw [← Real.rpow_add hρ_pos]; congr 1; ring
        calc Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2)) * (K_amp ^ p * ρ ^ (s + 2 * p - 2))
          _ = K_amp ^ p * Real.pi ^ (-(p - 1)) * (ρ ^ (-(2 * p - 2)) * ρ ^ (s + 2 * p - 2)) := by
              ring
          _ = K_amp ^ p * Real.pi ^ (-(p - 1)) * ρ ^ s := by rw [hρ_comb]
      have hr_cancel : ENNReal.ofReal (Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2))) *
          (ENNReal.ofReal (Real.pi ^ (p - 1) * ρ ^ (2 * p - 2)) *
            ∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume) =
          ∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h1 : Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2)) *
            (Real.pi ^ (p - 1) * ρ ^ (2 * p - 2)) = 1 := by
          have hp_c : Real.pi ^ (-(p - 1)) * Real.pi ^ (p - 1) = 1 := by
            rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
          have hρ_c : ρ ^ (-(2 * p - 2)) * ρ ^ (2 * p - 2) = 1 := by
            rw [← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero]
          calc Real.pi ^ (-(p - 1)) * ρ ^ (-(2 * p - 2)) * (Real.pi ^ (p - 1) * ρ ^ (2 * p - 2))
            _ = (Real.pi ^ (-(p - 1)) * Real.pi ^ (p - 1)) *
                  (ρ ^ (-(2 * p - 2)) * ρ ^ (2 * p - 2)) := by ring
            _ = 1 := by rw [hp_c, hρ_c, mul_one]
        rw [h1, ENNReal.ofReal_one, one_mul]
      rwa [hl, hr_cancel] at hmul
    -- Combine with `μ (closedBall x (4 * ρ)) ≤ μ (ball x (5 * ρ)) ≤ M' * 5^s * ρ^s`!
    have hμ_le : μ (closedBall x (4 * ρ)) ≤ ENNReal.ofReal (M' * 5 ^ s * ρ ^ s) := by
      have hsub : closedBall x (4 * ρ) ⊆ ball x (5 * ρ) :=
        closedBall_subset_ball (by linarith)
      refine (measure_mono hsub).trans ((hgrowth x (5 * ρ) (by positivity)).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by norm_num) hρ_pos.le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp [M']
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) s]
    calc ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹) *
          μ (closedBall x (4 * ρ))
      _ ≤ ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹) *
            ENNReal.ofReal (M' * 5 ^ s * ρ ^ s) := mul_le_mul_right hμ_le _
      _ = ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * ρ ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hM'_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) s).ne']
      _ ≤ ∫⁻ y in ball x ρ, ‖g y‖ₑ ^ p ∂volume := hρ_s_le
  -- Step C: Apply `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball`!
  have hvitali : ENNReal.ofReal (K_amp ^ p * Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹) * μ S ≤ N :=
    TauCeti.mul_measure_le_lintegral_of_forall_exists_ball hS_ball
  let W_fac : ℝ := K_amp ^ p * Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹
  have hW_pos : 0 < W_fac := by positivity
  have hmul_vit := mul_le_mul_right hvitali (ENNReal.ofReal (t ^ q * W_fac⁻¹))
  have hlhs_vit : ENNReal.ofReal (t ^ q * W_fac⁻¹) * (ENNReal.ofReal W_fac * μ S) =
      r ^ q * μ S := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      inv_mul_cancel₀ hW_pos.ne', mul_one, hr_eq, ENNReal.ofReal_rpow_of_pos ht_pos]
  have hrhs_vit : ENNReal.ofReal (t ^ q * W_fac⁻¹) * N =
      ENNReal.ofReal A_real * N ^ (q / p) := by
    rw [hN_eq, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_pos hn_pos, ← ENNReal.ofReal_mul hA_pos.le]
    congr 1
    have hK_amp_p : K_amp ^ p = c₀ ^ p * t ^ p * R ^ (-(s + p - 2)) := by
      dsimp [K_amp]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hc₀_pos.le ht_pos.le, ← Real.rpow_mul hR_pos.le]
      congr 2
      have : (1 - α) * p = -(s + p - 2) := by
        linarith [show (α - 1) * p = s + p - 2 by rw [hα_sub1, div_mul_cancel₀ _ hp_pos.ne']]
      exact this
    let γ : ℝ := (s + p - 2) / (2 - p)
    have hR_pow : R ^ (-(s + p - 2)) =
        ((2 * C_tail) ^ β)⁻¹ * (n_val ^ γ)⁻¹ * t ^ β := by
      have hdiv_inv : (2 * C_tail * n_val ^ (1 / p) / t) ^ (-β) =
          (t / (2 * C_tail * n_val ^ (1 / p))) ^ β := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      dsimp [R]
      rw [← Real.rpow_mul (by positivity),
        show p / (2 - p) * -(s + p - 2) = -β by dsimp [β]; ring, hdiv_inv,
        Real.div_rpow ht_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hn_pos.le,
        show 1 / p * β = γ by dsimp [β, γ]; field_simp [hp_pos.ne', h2p.ne'],
        div_eq_mul_inv, mul_inv]
      ring
    have ht_exp : p + β = q := by dsimp [β, q]; field_simp [h2p.ne']; ring
    have hK_amp_val : K_amp ^ p =
        c₀ ^ p * ((2 * C_tail) ^ β)⁻¹ * t ^ q * (n_val ^ γ)⁻¹ := by
      rw [hK_amp_p, hR_pow]
      calc c₀ ^ p * t ^ p * (((2 * C_tail) ^ β)⁻¹ * (n_val ^ γ)⁻¹ * t ^ β)
        _ = c₀ ^ p * ((2 * C_tail) ^ β)⁻¹ * (t ^ p * t ^ β) * (n_val ^ γ)⁻¹ := by ring
        _ = c₀ ^ p * ((2 * C_tail) ^ β)⁻¹ * t ^ q * (n_val ^ γ)⁻¹ := by
            rw [← Real.rpow_add ht_pos, ht_exp]
    have hn_exp : 1 + γ = q / p := by
      dsimp [γ, q]; field_simp [hp_pos.ne', h2p.ne']; ring
    have hn_comb : n_val ^ γ * n_val = n_val ^ (q / p) := by
      rw [← hn_exp, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    dsimp [W_fac, A_real]
    rw [hK_amp_val]
    have hc₀_inv : (c₀ ^ p)⁻¹ = c₀ ^ (-p) := (Real.rpow_neg hc₀_pos.le p).symm
    have hpi_inv : (Real.pi ^ (-(p - 1)))⁻¹ = Real.pi ^ (p - 1) := by
      rw [Real.rpow_neg Real.pi_pos.le, inv_inv]
    calc t ^ q * (c₀ ^ p * ((2 * C_tail) ^ β)⁻¹ * t ^ q * (n_val ^ γ)⁻¹ *
            Real.pi ^ (-(p - 1)) * (M' * 5 ^ s)⁻¹)⁻¹ * n_val
      _ = (M' * 5 ^ s) * (Real.pi ^ (-(p - 1)))⁻¹ * (c₀ ^ p)⁻¹ *
            ((2 * C_tail) ^ β) * (t ^ q * (t ^ q)⁻¹) * (n_val ^ γ * n_val) := by
          simp only [mul_inv, inv_inv]
          ring
      _ = M' * 5 ^ s * Real.pi ^ (p - 1) * c₀ ^ (-p) * (2 * C_tail) ^ β * n_val ^ (q / p) := by
          rw [hpi_inv, hc₀_inv, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht_pos q).ne',
            mul_one, hn_comb]
  rwa [hlhs_vit, hrhs_vit] at hmul_vit

/-- **Adams's trace theorem** for the first-order planar Riesz potential
`TauCeti.rieszPotential volume 1`: if `μ` is a Borel measure on `ℂ` with ball growth
`μ (ball x ρ) ≤ M ρ^s` (`1 ≤ s ≤ 2` — and more generally whenever `2 - p_tilde < s` and
`p_tilde ≤ r`, which automatically holds for all `1 < p_tilde < 2` and `s ≥ 1` since
`r = s * p_tilde / (2 - p_tilde) > p_tilde`), then `I_1 : L^{\tilde p}(ℂ) → L^r(μ)` is bounded. -/
theorem adams_rieszPotential_one_trace_eLpNorm_le {μ : Measure ℂ}
    {s M p_tilde r : ℝ} (hs1 : 1 ≤ s) (hM : 0 ≤ M)
    (hgrowth : ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ → μ (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ s))
    (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hr_eq : r = s * p_tilde / (2 - p_tilde)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ), AEStronglyMeasurable f volume →
      eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
  -- Pick off-diagonal Marcinkiewicz endpoints `1 < p₀ < p_tilde < p₁ < 2`!
  let p₀ : ℝ := (1 + p_tilde) / 2
  let p₁ : ℝ := (p_tilde + 2) / 2
  have hp₀_gt1 : 1 < p₀ := by dsimp [p₀]; linarith
  have hp₀_lt : p₀ < p_tilde := by dsimp [p₀]; linarith
  have hp₁_gt : p_tilde < p₁ := by dsimp [p₁]; linarith
  have hp₁_lt2 : p₁ < 2 := by dsimp [p₁]; linarith
  have hp₀_lt2 : p₀ < 2 := hp₀_lt.trans hp2
  have hp₁_gt1 : 1 < p₁ := hp1.trans hp₁_gt
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀_gt1
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans hp₁_gt1
  have hp_pos : 0 < p_tilde := zero_lt_one.trans hp1
  let q₀ : ℝ := s * p₀ / (2 - p₀)
  let q₁ : ℝ := s * p₁ / (2 - p₁)
  have h2p₀ : 0 < 2 - p₀ := sub_pos.mpr hp₀_lt2
  have h2p₁ : 0 < 2 - p₁ := sub_pos.mpr hp₁_lt2
  have h2p : 0 < 2 - p_tilde := sub_pos.mpr hp2
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hpq₀ : p₀ ≤ q₀ := by
    dsimp [q₀]
    rw [le_div_iff₀ h2p₀]
    nlinarith
  have hpq₁ : p₁ ≤ q₁ := by
    dsimp [q₁]
    rw [le_div_iff₀ h2p₁]
    nlinarith
  have hqq : q₀ ≠ q₁ := by
    have hlt : q₀ < q₁ := by
      dsimp [q₀, q₁]
      rw [div_lt_div_iff₀ h2p₀ h2p₁]
      have hp01 : p₀ < p₁ := hp₀_lt.trans hp₁_gt
      nlinarith
    exact hlt.ne
  -- Interpolation parameter `θ ∈ (0, 1)` solving `1 / p_tilde = (1 - θ) / p₀ + θ / p₁`:
  let θ : ℝ := (1 / p₀ - 1 / p_tilde) / (1 / p₀ - 1 / p₁)
  have hinv_lt1 : 1 / p₁ < 1 / p_tilde := one_div_lt_one_div_of_lt hp_pos hp₁_gt
  have hinv_lt0 : 1 / p_tilde < 1 / p₀ := one_div_lt_one_div_of_lt hp₀_pos hp₀_lt
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hinv_lt0) (sub_pos.mpr (hinv_lt1.trans hinv_lt0))
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr (hinv_lt1.trans hinv_lt0))).mpr (by linarith)
  have hp_interp : p_tilde⁻¹ = (1 - θ) / p₀ + θ / p₁ := by
    have hden : 1 / p₀ - 1 / p₁ ≠ 0 := (sub_pos.mpr (hinv_lt1.trans hinv_lt0)).ne'
    dsimp [θ]
    field_simp [hden, hp₀_pos.ne', hp₁_pos.ne', hp_pos.ne']
    ring
  have hq_interp : r⁻¹ = (1 - θ) / q₀ + θ / q₁ := by
    have hrel : ∀ {pi qi : ℝ}, pi ≠ 0 → qi = s * pi / (2 - pi) →
        qi⁻¹ = (2 * pi⁻¹ - 1) / s := fun {pi qi} hpi hqi ↦ by
      rw [hqi, inv_div]
      field_simp [hs_pos.ne', hpi]
    have hq₀_inv : q₀⁻¹ = (2 * p₀⁻¹ - 1) / s := hrel hp₀_pos.ne' rfl
    have hq₁_inv : q₁⁻¹ = (2 * p₁⁻¹ - 1) / s := hrel hp₁_pos.ne' rfl
    rw [hrel hp_pos.ne' hr_eq, div_eq_mul_inv (1 - θ) q₀, div_eq_mul_inv θ q₁,
      hq₀_inv, hq₁_inv, hp_interp]
    field_simp [hs_pos.ne', hp₀_pos.ne', hp₁_pos.ne']
    ring
  -- Weak-type bounds at `(p₀, q₀)` and `(p₁, q₁)`:
  obtain ⟨A₀, hA₀_top, hweak₀⟩ :=
    adams_rieszPotential_one_weak_type (p := p₀) (by linarith) hM hgrowth hp₀_gt1 hp₀_lt2
  obtain ⟨A₁, hA₁_top, hweak₁⟩ :=
    adams_rieszPotential_one_weak_type (p := p₁) (by linarith) hM hgrowth hp₁_gt1 hp₁_lt2
  -- Subadditivity of `TauCeti.rieszPotential volume 1`:
  have hsubadd : ∀ (g h : ℂ → ℂ), AEMeasurable g volume → AEMeasurable h volume →
      TauCeti.rieszPotential volume 1 (g + h) ≤ᵐ[μ]
        TauCeti.rieszPotential volume 1 g + TauCeti.rieszPotential volume 1 h :=
    fun g h hg _ ↦ ae_of_all _ fun x ↦
      TauCeti.rieszPotential_add_le (g := h) hg.eNorm x
  -- Off-diagonal Marcinkiewicz constant:
  let C_marc : ℝ≥0∞ :=
    ENNReal.ofReal (r / |r - q₀|) * (A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q₀))) +
      ENNReal.ofReal (r / |r - q₁|) * (A₁ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q₁)))
  have hC_marc_top : C_marc ≠ (∞ : ℝ≥0∞) := by
    dsimp [C_marc]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA₀_top ENNReal.ofReal_ne_top),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA₁_top ENNReal.ofReal_ne_top)⟩
  let C_out : ℝ := C_marc.toReal ^ (1 / r) + 1
  refine ⟨C_out, by positivity, fun f hf ↦ ?_⟩
  have hIf_meas : AEMeasurable (TauCeti.rieszPotential volume 1 f) μ :=
    aemeasurable_rieszPotential_one hf.aemeasurable.eNorm μ
  have hmarc := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow
    (μ := volume) (ν := μ) (T := TauCeti.rieszPotential volume 1)
    hf.aemeasurable hIf_meas (hp₀_lt.trans hp₁_gt).ne hp₀_pos hp₁_pos hpq₀ hpq₁ hqq
    hθ0 hθ1 hp_interp hq_interp (d := 1 / 2) (e := 1 / 2)
    one_half_pos one_half_pos (by norm_num) hsubadd hweak₀ hweak₁
  -- Convert `lintegral` bound to `eLpNorm` bound!
  have hr_enn_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hp_enn_ne0 : ENNReal.ofReal p_tilde ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top
      hIf_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hp_pos.le]
  simp_rw [eNorm_eq_self]
  have hrpow_marc := ENNReal.rpow_le_rpow hmarc (one_div_nonneg.mpr hr_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
    ← ENNReal.rpow_mul, show r / p_tilde * (1 / r) = 1 / p_tilde by field_simp [hr_pos.ne']]
    at hrpow_marc
  refine hrpow_marc.trans (mul_le_mul_left ?_ _)
  calc C_marc ^ (1 / r)
    _ = ENNReal.ofReal (C_marc.toReal ^ (1 / r)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hr_pos.le),
          ENNReal.ofReal_toReal hC_marc_top]
    _ ≤ ENNReal.ofReal C_out := ENNReal.ofReal_le_ofReal (by dsimp [C_out]; linarith)

/-! ### Section 3: Planar Lipschitz boundary Ahlfors `1`-upper regularity -/

/-- Canonical planar arclength measure `μHE[1]` restricted to `frontier Ω` (`∂Ω ⊆ ℂ`). -/
noncomputable def planarLipschitzBoundaryMeasure (Ω : Set ℂ) : Measure ℂ :=
  (μHE[1] : Measure ℂ).restrict (frontier Ω)

theorem planarLipschitzBoundaryMeasure_def (Ω : Set ℂ) :
    planarLipschitzBoundaryMeasure Ω = (μHE[1] : Measure ℂ).restrict (frontier Ω) := (rfl)

/-- In a single Lipschitz boundary chart `(e, φ, a, b)` for `Ω ⊆ ℂ` modelled on `ℝ × ℝ` with
Lipschitz constant `L`, every planar ball `ball x ρ` has chart-restricted `μHE[1]` boundary
measure at most `ENNReal.ofReal (2 * (L + 1) * ρ)`. -/
private lemma euclideanHausdorffMeasure_frontier_inter_chart_ball_le
    {Ω : Set ℂ} {L : ℝ≥0} {e : ℂ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {φ : ℝ → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) (x : ℂ) (ρ : ℝ) :
    (μHE[1] : Measure ℂ) (frontier Ω ∩ e ⁻¹' TauCeti.normalCylinder a b ∩ ball x ρ) ≤
      ENNReal.ofReal (2 * ((L : ℝ) + 1) * ρ) := by
  let S : Set ℝ := ball (e x).snd ρ
  have hsub : frontier Ω ∩ e ⁻¹' TauCeti.normalCylinder a b ∩ ball x ρ ⊆
      (fun y : ℝ ↦ e.symm (TauCeti.normalGraphEmbedding φ y)) '' S := by
    rintro z ⟨⟨hzF, hzC⟩, hzb⟩
    have hz_param : z ∈ (fun y : ℝ ↦ e.symm (TauCeti.normalGraphEmbedding φ y)) ''
        (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b) := by
      rw [hc.image_boundaryParametrization]
      exact ⟨hzF, hzC⟩
    obtain ⟨y, -, rfl⟩ := hz_param
    refine ⟨y, ?_, rfl⟩
    rw [mem_ball, Real.dist_eq]
    rw [mem_ball] at hzb
    have hiso : dist (e.symm (TauCeti.normalGraphEmbedding φ y)) x =
        dist (TauCeti.normalGraphEmbedding φ y) (e x) := by
      simpa using e.isometry.dist_eq (e.symm (TauCeti.normalGraphEmbedding φ y)) x |>.symm
    rw [hiso, dist_eq_norm] at hzb
    have hproj : |y - (e x).snd| ≤ ‖TauCeti.normalGraphEmbedding φ y - e x‖ := by
      let d : WithLp 2 (ℝ × ℝ) := TauCeti.normalGraphEmbedding φ y - e x
      have hd : ‖d‖ = Real.sqrt (‖d.fst‖ ^ 2 + ‖d.snd‖ ^ 2) := WithLp.prod_norm_eq_of_L2 d
      have hle : |d.snd| ≤ ‖d‖ := by
        rw [hd, ← Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg d.fst])
      simpa [d] using hle
    exact hproj.trans_lt hzb
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  calc (μHE[1] : Measure ℂ) (frontier Ω ∩ e ⁻¹' TauCeti.normalCylinder a b ∩ ball x ρ)
    _ ≤ (μHE[1] : Measure ℂ)
          ((fun y : ℝ ↦ e.symm (TauCeti.normalGraphEmbedding φ y)) '' S) :=
        measure_mono hsub
    _ = (μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ)))
          (TauCeti.normalGraphEmbedding φ '' S) := by
        rw [hdim, ← image_image, e.symm.isometry.euclideanHausdorffMeasure_image]
    _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ ℝ * volume S :=
        hc.lipschitzWith.euclideanHausdorffMeasure_normalGraphEmbedding_image_le S
    _ = ENNReal.ofReal (2 * ((L : ℝ) + 1) * ρ) := by
        rw [hdim, pow_one, Real.volume_ball, ← ENNReal.ofReal_coe_nnreal,
          NNReal.coe_add, NNReal.coe_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Ahlfors `1`-upper regularity and finiteness** of `planarLipschitzBoundaryMeasure Ω` for any
bounded planar Lipschitz domain `Ω ⊆ ℂ` (`Ω.IsLipschitzDomain ℝ` and `Bornology.IsBounded Ω`):
`planarLipschitzBoundaryMeasure Ω` is a finite measure (`IsFiniteMeasure`, hence `SFinite`) and
satisfies `planarLipschitzBoundaryMeasure Ω (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ (1 : ℝ))` for all
`x : ℂ` and `ρ > 0`. -/
theorem planarLipschitzBoundaryMeasure_ball_le {Ω : Set ℂ}
    (hΩ_lip : Ω.IsLipschitzDomain ℝ) (hΩ_bdd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (planarLipschitzBoundaryMeasure Ω) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ →
        planarLipschitzBoundaryMeasure Ω (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ (1 : ℝ)) := by
  have hK_cpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  have hat : ∀ x : frontier Ω,
      ∃ (L : ℝ≥0) (e : ℂ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)) (φ : ℝ → ℝ) (a b : ℝ),
        Ω.IsLipschitzChartWith L e φ a b ∧ e x.1 = 0 := by
    intro ⟨x, hx⟩
    obtain ⟨L, hL⟩ :=
      (Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hΩ_lip) x hx
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hL
    exact ⟨L, e, φ, a, b, hchart, hex⟩
  choose L_pt e_pt φ_pt a_pt b_pt hchart_pt hex_pt using hat
  obtain ⟨t, hcover⟩ := hK_cpt.elim_finite_subcover
    (fun x : frontier Ω ↦ e_pt x ⁻¹' TauCeti.normalCylinder (a_pt x) (b_pt x))
    (fun x ↦ (TauCeti.isOpen_normalCylinder _ _).preimage (e_pt x).continuous)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
      simpa [mem_preimage, hex_pt ⟨x, hx⟩] using
        TauCeti.zero_mem_normalCylinder (E := ℝ)
          (hchart_pt ⟨x, hx⟩).toIsLipschitzChart.height_pos
          (hchart_pt ⟨x, hx⟩).toIsLipschitzChart.radius_pos⟩
  let K_max : ℝ≥0 := t.sup L_pt
  let M : ℝ := ((t.card : ℝ) + 1) * (2 * ((K_max : ℝ) + 1))
  have hM_pos : 0 < M := by positivity
  have hball_le : ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ →
      planarLipschitzBoundaryMeasure Ω (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ (1 : ℝ)) := by
    intro x ρ hρ
    rw [planarLipschitzBoundaryMeasure_def, Measure.restrict_apply measurableSet_ball,
      inter_comm]
    have hsub : frontier Ω ∩ ball x ρ ⊆
        ⋃ p ∈ t, frontier Ω ∩ e_pt p ⁻¹' TauCeti.normalCylinder (a_pt p) (b_pt p) ∩ ball x ρ := by
      rintro z ⟨hzF, hzb⟩
      obtain ⟨p, hp_mem, hpC⟩ := mem_iUnion₂.mp (hcover hzF)
      exact mem_biUnion hp_mem ⟨⟨hzF, hpC⟩, hzb⟩
    calc (μHE[1] : Measure ℂ) (frontier Ω ∩ ball x ρ)
      _ ≤ (μHE[1] : Measure ℂ)
            (⋃ p ∈ t,
              frontier Ω ∩ e_pt p ⁻¹' TauCeti.normalCylinder (a_pt p) (b_pt p) ∩ ball x ρ) :=
          measure_mono hsub
      _ ≤ ∑ p ∈ t, (μHE[1] : Measure ℂ)
            (frontier Ω ∩ e_pt p ⁻¹' TauCeti.normalCylinder (a_pt p) (b_pt p) ∩ ball x ρ) :=
          measure_biUnion_finset_le t _
      _ ≤ ∑ _p ∈ t, ENNReal.ofReal (2 * ((K_max : ℝ) + 1) * ρ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact euclideanHausdorffMeasure_frontier_inter_chart_ball_le
            ((hchart_pt p).weaken (t.le_sup hp)) x ρ
      _ = (t.card : ℝ≥0∞) * ENNReal.ofReal (2 * ((K_max : ℝ) + 1) * ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (M * ρ ^ (1 : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.rpow_one]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [M]
          nlinarith [K_max.coe_nonneg, hρ.le]
  refine ⟨⟨?_⟩, M, hM_pos, hball_le⟩
  obtain ⟨R_b, hR_b⟩ := hK_cpt.isBounded.subset_ball (0 : ℂ)
  let R_big : ℝ := max R_b 1
  have hR_big_pos : 0 < R_big := by positivity
  have huniv_eq : planarLipschitzBoundaryMeasure Ω univ =
      planarLipschitzBoundaryMeasure Ω (ball 0 R_big) := by
    rw [planarLipschitzBoundaryMeasure_def, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr]
    exact hR_b.trans (ball_subset_ball (le_max_left R_b 1))
  rw [huniv_eq]
  exact (hball_le 0 R_big hR_big_pos).trans_lt ENNReal.ofReal_lt_top

/-- Bounded planar Lipschitz boundary `L^{\tilde p}(ℂ) → L^r(∂Ω, dσ)` trace inequality for both
`TauCeti.rieszPotential volume 1` and `rieszPotentialOp`, where `r = p_tilde / (2 - p_tilde)`
(`1 / r = 2 / p_tilde - 1`, `1 < p_tilde < 2`). -/
theorem planarLipschitzBoundary_rieszPotential_eLpNorm_le {Ω : Set ℂ}
    (hΩ_lip : Ω.IsLipschitzDomain ℝ) (hΩ_bdd : Bornology.IsBounded Ω)
    {p_tilde r : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hr_eq : r = p_tilde / (2 - p_tilde)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ), AEStronglyMeasurable f volume →
      eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal r)
          (planarLipschitzBoundaryMeasure Ω) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume ∧
      eLpNorm (rieszPotentialOp f) (ENNReal.ofReal r) (planarLipschitzBoundaryMeasure Ω) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
  obtain ⟨hfin, M, hM_pos, hgrowth⟩ := planarLipschitzBoundaryMeasure_ball_le hΩ_lip hΩ_bdd
  have : SFinite (planarLipschitzBoundaryMeasure Ω) := inferInstance
  have hr_pos : 0 < r := by
    rw [hr_eq]
    exact div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp2)
  have hr_enn_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_eq1 : r = 1 * p_tilde / (2 - p_tilde) := by rw [one_mul, hr_eq]
  obtain ⟨C, hC_pos, hC⟩ := adams_rieszPotential_one_trace_eLpNorm_le
    (μ := planarLipschitzBoundaryMeasure Ω) (s := 1) le_rfl hM_pos.le hgrowth hp1 hp2 hr_eq1
  refine ⟨C, hC_pos, fun f hf ↦ ⟨hC f hf, ?_⟩⟩
  have hmeas_op : AEStronglyMeasurable (rieszPotentialOp f) (planarLipschitzBoundaryMeasure Ω) :=
    aestronglyMeasurable_rieszPotentialOp hf _
  have hmeas_pot : AEStronglyMeasurable (TauCeti.rieszPotential volume 1 f)
      (planarLipschitzBoundaryMeasure Ω) :=
    (aemeasurable_rieszPotential_one hf.aemeasurable.eNorm _).aestronglyMeasurable
  refine (le_of_le_of_eq ?_
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top hmeas_pot).symm).trans
    (hC f hf)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top hmeas_op]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simpa only [eNorm_eq_self] using enorm_rieszPotentialOp_le_rieszPotential f x

/-! ### Section 4: Adjoint / dual Riesz potential bound `L^{r'}(μ) → L^{\tilde p'}(ℂ)` -/

/-- Borel measurability and `L^{\tilde p'}(ℂ)` norm bound for the adjoint Riesz potential
`z ↦ ∫ x, g x / (‖z - x‖ : ℂ) ∂μ` whenever `μ` is an `SFinite` Borel measure on `ℂ` with ball
growth `μ (ball x ρ) ≤ M ρ^s` (`1 ≤ s`), `1 < p_tilde < 2`, `r = s * p_tilde / (2 - p_tilde)`,
`Real.HolderConjugate p_tilde p_tilde'`, `Real.HolderConjugate r r'`, and `g ∈ L^{r'}(μ)`. -/
theorem dual_rieszPotential_measure_eLpNorm_le {μ : Measure ℂ} [SFinite μ]
    {s M p_tilde p_tilde' r r' : ℝ} (hs1 : 1 ≤ s) (hM : 0 ≤ M)
    (hgrowth : ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ → μ (ball x ρ) ≤ ENNReal.ofReal (M * ρ ^ s))
    (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hr_eq : r = s * p_tilde / (2 - p_tilde))
    (hp_conj : Real.HolderConjugate p_tilde p_tilde')
    (hr_conj : Real.HolderConjugate r r') :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : ℂ → ℂ}, MemLp g (ENNReal.ofReal r') μ →
      AEStronglyMeasurable (fun z : ℂ ↦ ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ) volume ∧
      (∫⁻ z : ℂ, (∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g x‖ₑ ∂μ) ^ p_tilde' ∂volume) ^
          (1 / p_tilde') ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ ∧
      eLpNorm (fun z : ℂ ↦ ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ) (ENNReal.ofReal p_tilde') volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ := by
  have hp_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp'_gt1 : 1 < p_tilde' := hp_conj.symm.lt
  have hp'_pos : 0 < p_tilde' := zero_lt_one.trans hp'_gt1
  have hr_gt1 : 1 < r := hr_conj.lt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr'_gt1 : 1 < r' := hr_conj.symm.lt
  have hr'_pos : 0 < r' := zero_lt_one.trans hr'_gt1
  obtain ⟨C, hC_pos, hAdams⟩ :=
    adams_rieszPotential_one_trace_eLpNorm_le hs1 hM hgrowth hp1 hp2 hr_eq
  refine ⟨C, hC_pos, fun {g} hg ↦ ?_⟩
  -- Measurability of `G_pos z := ∫⁻ x, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g x‖ₑ ∂μ`:
  have hg_asm : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  let g_meas : ℂ → ℂ := hg_asm.mk g
  have hg_ae : g =ᵐ[μ] g_meas := hg_asm.ae_eq_mk
  have hg_sm : StronglyMeasurable g_meas := hg_asm.stronglyMeasurable_mk
  let G_pos : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g x‖ₑ ∂μ
  have hG_pos_eq : ∀ z : ℂ, G_pos z = ∫⁻ x : ℂ, ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g_meas x‖ₑ ∂μ :=
    fun z ↦ lintegral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hG_pos_meas : Measurable G_pos := by
    have hm_prod : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ₑ ^ (-1 : ℝ) * ‖g_meas p.2‖ₑ :=
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ₑ ^ (-1 : ℝ)).mul
        (hg_sm.eNorm.comp measurable_snd)
    simpa only [funext hG_pos_eq] using hm_prod.lintegral_prod_right'
  -- Measurability of the Bochner integral `G_boch z := ∫ x, g x / (‖z - x‖ : ℂ) ∂μ`:
  let G_boch : ℂ → ℂ := fun z ↦ ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ
  have hG_boch_eq : ∀ z : ℂ, G_boch z = ∫ x : ℂ, g_meas x / (‖z - x‖ : ℂ) ∂μ :=
    fun z ↦ integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hG_boch_meas : AEStronglyMeasurable G_boch volume := by
    have hsm_prod : StronglyMeasurable fun p : ℂ × ℂ ↦ g_meas p.2 / (‖p.1 - p.2‖ : ℂ) :=
      (hg_sm.comp_measurable measurable_snd).div
        (Complex.continuous_ofReal.comp
          ((continuous_fst.sub continuous_snd).norm)).stronglyMeasurable
    simpa only [funext hG_boch_eq] using hsm_prod.integral_prod_right'.aestronglyMeasurable
  -- Pointwise domination `‖G_boch z‖ₑ ≤ G_pos z`:
  have hG_dom : ∀ z : ℂ, ‖G_boch z‖ₑ ≤ G_pos z := fun z ↦ by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    rw [div_eq_mul_inv, eNorm_mul, ← ofReal_norm (_⁻¹ : ℂ), norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), ← ofReal_norm (z - x), ENNReal.rpow_neg_one, mul_comm]
    gcongr
    rcases eq_or_lt_of_le (norm_nonneg (z - x)) with h0 | hpos
    · simp [← h0]
    · rw [ENNReal.ofReal_inv_of_pos hpos]
  -- Duality bound for `N := (∫⁻ z, (G_pos z) ^ p_tilde' ∂volume)`:
  have hG_pos_bound :
      (∫⁻ z : ℂ, G_pos z ^ p_tilde' ∂volume) ^ (1 / p_tilde') ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ := by
    let G_tr : ℕ → ℂ → ℝ≥0∞ := fun k z ↦
      (ball (0 : ℂ) (k + 1 : ℝ)).indicator (fun z ↦ min (G_pos z) (k + 1 : ℝ≥0∞)) z
    have hG_tr_meas : ∀ k : ℕ, Measurable (G_tr k) := fun k ↦
      (hG_pos_meas.min measurable_const).indicator measurableSet_ball
    have hG_tr_le : ∀ k : ℕ, ∀ z : ℂ, G_tr k z ≤ G_pos z := fun k z ↦ by
      dsimp [G_tr]
      by_cases hz : z ∈ ball (0 : ℂ) (k + 1 : ℝ)
      · rw [indicator_of_mem hz]; exact min_le_left _ _
      · rw [indicator_of_notMem hz]; exact zero_le
    have hG_tr_mono : Monotone fun k : ℕ ↦ fun z : ℂ ↦ G_tr k z ^ p_tilde' := by
      intro k m hkm z
      refine ENNReal.rpow_le_rpow ?_ hp'_pos.le
      dsimp [G_tr]
      have hsub_b : ball (0 : ℂ) (k + 1 : ℝ) ⊆ ball (0 : ℂ) (m + 1 : ℝ) :=
        ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hkm 1)
      by_cases hz : z ∈ ball (0 : ℂ) (k + 1 : ℝ)
      · rw [indicator_of_mem hz, indicator_of_mem (hsub_b hz)]
        exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hkm 1)
      · rw [indicator_of_notMem hz]; exact zero_le
    have hG_tr_tend : ∀ z : ℂ,
        Tendsto (fun k : ℕ ↦ G_tr k z ^ p_tilde') atTop (𝓝 (G_pos z ^ p_tilde')) := by
      intro z
      refine (ENNReal.continuous_rpow_const.tendsto (G_pos z)).comp ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖z‖
      rcases eq_or_ne (G_pos z) (∞ : ℝ≥0∞) with htop | hfin
      · rw [htop, ENNReal.tendsto_nhds_top_iff_nnreal]
        intro b
        obtain ⟨kb, hkb⟩ := exists_nat_gt (b : ℝ)
        filter_upwards [Filter.eventually_ge_atTop (max k₀ kb)] with k hk
        have hzk : z ∈ ball (0 : ℂ) (k + 1 : ℝ) := by
          rw [mem_ball_zero_iff]
          have : (k₀ : ℝ) ≤ k := by exact_mod_cast (le_max_left k₀ kb).trans hk
          linarith
        dsimp [G_tr]
        rw [indicator_of_mem hzk, htop, min_eq_right le_top]
        have hkb_le : (kb : ℝ) ≤ k := by exact_mod_cast (le_max_right k₀ kb).trans hk
        have hlt_real : (b : ℝ) < (k : ℝ) + 1 := by linarith
        exact (ENNReal.coe_lt_coe.mpr (show b < (k + 1 : ℝ≥0) by exact_mod_cast hlt_real)).trans_eq
          (by push_cast; rfl)
      · obtain ⟨k₁, hk₁⟩ := exists_nat_gt (G_pos z).toReal
        refine tendsto_atTop_of_eventually_const (i₀ := max k₀ k₁) fun k hk ↦ ?_
        have hzk : z ∈ ball (0 : ℂ) (k + 1 : ℝ) := by
          rw [mem_ball_zero_iff]
          have : (k₀ : ℝ) ≤ k := by exact_mod_cast (le_max_left k₀ k₁).trans hk
          linarith
        dsimp [G_tr]
        rw [indicator_of_mem hzk]
        refine min_eq_left ?_
        rw [← ENNReal.ofReal_toReal hfin]
        have hk₁_le : (k₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right k₀ k₁).trans hk
        calc ENNReal.ofReal (G_pos z).toReal
          _ ≤ ENNReal.ofReal ((k : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
          _ = (k + 1 : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
                ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    -- Bound each finite lintegral `N_k := ∫⁻ z, (G_tr k z) ^ p_tilde' ∂volume`!
    have hN_k_bound : ∀ k : ℕ,
        (∫⁻ z : ℂ, G_tr k z ^ p_tilde' ∂volume) ^ (1 / p_tilde') ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ := by
      intro k
      set N_k : ℝ≥0∞ := ∫⁻ z : ℂ, G_tr k z ^ p_tilde' ∂volume
      rcases eq_or_ne N_k 0 with hN0 | hN_pos
      · rw [hN0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      have hN_fin : N_k ≠ (∞ : ℝ≥0∞) := by
        have hpt : ∀ z : ℂ, G_tr k z ^ p_tilde' ≤
            (ball (0 : ℂ) (k + 1 : ℝ)).indicator
              (fun _ ↦ ((k + 1 : ℝ≥0∞) ^ p_tilde')) z := fun z ↦ by
          dsimp [G_tr]
          by_cases hz : z ∈ ball (0 : ℂ) (k + 1 : ℝ)
          · rw [indicator_of_mem hz, indicator_of_mem hz]
            exact ENNReal.rpow_le_rpow (min_le_right _ _) hp'_pos.le
          · rw [indicator_of_notMem hz, indicator_of_notMem hz,
              ENNReal.zero_rpow_of_pos hp'_pos]
        refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
        exact ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp'_pos.le (by finiteness))
          measure_ball_lt_top.ne
      -- Define real-valued `h_k : ℂ → ℂ` with `‖h_k z‖ₑ = (G_tr k z) ^ (p_tilde' - 1)`!
      let h_k : ℂ → ℂ := fun z ↦ (((G_tr k z).toReal ^ (p_tilde' - 1) : ℝ) : ℂ)
      have hh_meas : Measurable h_k := by
        have : Measurable fun z : ℂ ↦ (G_tr k z).toReal ^ (p_tilde' - 1) :=
          (hG_tr_meas k).ennreal_toReal.pow_const _
        exact Complex.continuous_ofReal.measurable.comp this
      have hG_tr_fin : ∀ z : ℂ, G_tr k z ≠ (∞ : ℝ≥0∞) := fun z ↦ by
        dsimp [G_tr]
        by_cases hz : z ∈ ball (0 : ℂ) (k + 1 : ℝ)
        · rw [indicator_of_mem hz]
          exact ne_top_of_le_ne_top (by finiteness) (min_le_right _ _)
        · rw [indicator_of_notMem hz]; simp
      have hh_enorm : ∀ z : ℂ, ‖h_k z‖ₑ = G_tr k z ^ (p_tilde' - 1) := fun z ↦ by
        dsimp [h_k]
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hp'_gt1).le,
          ENNReal.ofReal_toReal (hG_tr_fin z)]
      -- Compute `eLpNorm h_k p_tilde = N_k ^ (1 / p_tilde)`:
      have hp_p' : (p_tilde' - 1) * p_tilde = p_tilde' := by
        have hrel := hp_conj.inv_add_inv_eq_one
        field_simp [hp_pos.ne', hp'_pos.ne'] at hrel ⊢
        linarith
      have hh_norm : eLpNorm h_k (ENNReal.ofReal p_tilde) volume = N_k ^ (1 / p_tilde) := by
        have hp_enn_ne0 : ENNReal.ofReal p_tilde ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top
          hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
        congr 1
        refine lintegral_congr fun z ↦ ?_
        rw [hh_enorm z, ← ENNReal.rpow_mul, hp_p']
      -- Tonelli + Hölder:
      have htonelli :
          ∫⁻ z : ℂ, G_pos z * ‖h_k z‖ₑ ∂volume =
            ∫⁻ x : ℂ, TauCeti.rieszPotential volume 1 h_k x * ‖g x‖ₑ ∂μ := by
        have hlhs : ∫⁻ z : ℂ, G_pos z * ‖h_k z‖ₑ ∂volume =
            ∫⁻ z : ℂ, ∫⁻ x : ℂ, (‖z - x‖ₑ ^ (-1 : ℝ) * ‖h_k z‖ₑ) * ‖g_meas x‖ₑ ∂μ ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          have hm_x : Measurable fun x : ℂ ↦ ‖z - x‖ₑ ^ (-1 : ℝ) * ‖g_meas x‖ₑ :=
            (by fun_prop : Measurable fun x : ℂ ↦ ‖z - x‖ₑ ^ (-1 : ℝ)).mul hg_sm.eNorm
          rw [hG_pos_eq z, ← lintegral_mul_const _ hm_x]
          exact lintegral_congr fun x ↦ by ring
        have hm_ton : Measurable fun p : ℂ × ℂ ↦
            (‖p.1 - p.2‖ₑ ^ (-1 : ℝ) * ‖h_k p.1‖ₑ) * ‖g_meas p.2‖ₑ :=
          ((by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ₑ ^ (-1 : ℝ)).mul
            (hh_meas.eNorm.comp measurable_fst)).mul (hg_sm.eNorm.comp measurable_snd)
        rw [hlhs, lintegral_lintegral_swap hm_ton.aemeasurable]
        have hrhs1 : ∀ x : ℂ,
            (∫⁻ z : ℂ, (‖z - x‖ₑ ^ (-1 : ℝ) * ‖h_k z‖ₑ) * ‖g_meas x‖ₑ ∂volume) =
              TauCeti.rieszPotential volume 1 h_k x * ‖g_meas x‖ₑ := fun x ↦ by
          have hm_z : Measurable fun z : ℂ ↦ ‖z - x‖ₑ ^ (-1 : ℝ) * ‖h_k z‖ₑ :=
            (by fun_prop : Measurable fun z : ℂ ↦ ‖z - x‖ₑ ^ (-1 : ℝ)).mul hh_meas.eNorm
          rw [lintegral_mul_const _ hm_z, TauCeti.rieszPotential_def,
            Complex.finrank_real_complex, show (1 : ℝ) - (2 : ℕ) = -1 by norm_num]
          congr 1
          exact lintegral_congr fun z ↦ by
            rw [← ofReal_norm (z - x), ← ofReal_norm (x - z), norm_sub_rev]
        rw [lintegral_congr hrhs1]
        exact lintegral_congr_ae (hg_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      have hNk_le : N_k ≤ ENNReal.ofReal C * N_k ^ (1 / p_tilde) *
          eLpNorm g (ENNReal.ofReal r') μ := by
        calc N_k
          _ = ∫⁻ z : ℂ, G_tr k z * G_tr k z ^ (p_tilde' - 1) ∂volume := by
              refine lintegral_congr fun z ↦ ?_
              rcases eq_or_ne (G_tr k z) 0 with hz0 | hz_pos
              · rw [hz0, ENNReal.zero_rpow_of_pos hp'_pos, zero_mul]
              · conv_lhs => rw [show p_tilde' = 1 + (p_tilde' - 1) by ring,
                  ENNReal.rpow_add _ _ hz_pos (hG_tr_fin z), ENNReal.rpow_one]
          _ ≤ ∫⁻ z : ℂ, G_pos z * ‖h_k z‖ₑ ∂volume := by
              refine lintegral_mono fun z ↦ ?_
              rw [hh_enorm z]
              exact mul_le_mul_left (hG_tr_le k z) _
          _ = ∫⁻ x : ℂ, TauCeti.rieszPotential volume 1 h_k x * ‖g x‖ₑ ∂μ := htonelli
          _ ≤ (∫⁻ x : ℂ, TauCeti.rieszPotential volume 1 h_k x ^ r ∂μ) ^ (1 / r) *
                (∫⁻ x : ℂ, ‖g x‖ₑ ^ r' ∂μ) ^ (1 / r') :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr_conj
                (aemeasurable_rieszPotential_one hh_meas.aemeasurable.eNorm μ)
                hg_asm.aemeasurable.eNorm
          _ = eLpNorm (TauCeti.rieszPotential volume 1 h_k) (ENNReal.ofReal r) μ *
                eLpNorm g (ENNReal.ofReal r') μ := by
              have hr_enn_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
              have hr'_enn_ne0 : ENNReal.ofReal r' ≠ 0 := (ENNReal.ofReal_pos.mpr hr'_pos).ne'
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_enn_ne0 ENNReal.ofReal_ne_top
                  (aemeasurable_rieszPotential_one hh_meas.aemeasurable.eNorm
                    μ).aestronglyMeasurable,
                eLpNorm_eq_lintegral_rpow_eNorm_toReal hr'_enn_ne0 ENNReal.ofReal_ne_top hg_asm,
                ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hr'_pos.le]
              simp_rw [eNorm_eq_self]
          _ ≤ (ENNReal.ofReal C * eLpNorm h_k (ENNReal.ofReal p_tilde) volume) *
                eLpNorm g (ENNReal.ofReal r') μ :=
              mul_le_mul_left (hAdams h_k hh_meas.aestronglyMeasurable) _
          _ = ENNReal.ofReal C * N_k ^ (1 / p_tilde) * eLpNorm g (ENNReal.ofReal r') μ := by
              rw [hh_norm]
      -- Cancel `N_k ^ (1 / p_tilde)` (`0 < N_k < ∞`) using `1 - 1 / p_tilde = 1 / p_tilde'`!
      have hN_pow_ne0 : N_k ^ (1 / p_tilde) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN_pos) hN_fin).ne'
      have hN_pow_fin : N_k ^ (1 / p_tilde) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hN_fin
      have hN_split : N_k = N_k ^ (1 / p_tilde') * N_k ^ (1 / p_tilde) := by
        have hsum : 1 / p_tilde' + 1 / p_tilde = 1 := by
          simpa only [one_div] using hp_conj.symm.inv_add_inv_eq_one
        conv_lhs => rw [← ENNReal.rpow_one N_k, ← hsum, ENNReal.rpow_add _ _ hN_pos hN_fin]
      have hNk_le' : N_k ^ (1 / p_tilde') * N_k ^ (1 / p_tilde) ≤
          (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ) * N_k ^ (1 / p_tilde) := by
        calc N_k ^ (1 / p_tilde') * N_k ^ (1 / p_tilde)
          _ = N_k := hN_split.symm
          _ ≤ ENNReal.ofReal C * N_k ^ (1 / p_tilde) * eLpNorm g (ENNReal.ofReal r') μ := hNk_le
          _ = (ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r') μ) * N_k ^ (1 / p_tilde) := by
              ring
      exact (ENNReal.mul_le_mul_iff_left hN_pow_ne0 hN_pow_fin).mp hNk_le'
    -- Pass `k → ∞` by monotone convergence!
    have hmct : Tendsto (fun k : ℕ ↦ ∫⁻ z : ℂ, G_tr k z ^ p_tilde' ∂volume) atTop
        (𝓝 (∫⁻ z : ℂ, G_pos z ^ p_tilde' ∂volume)) :=
      lintegral_tendsto_of_tendsto_of_monotone
        (fun k ↦ ((hG_tr_meas k).pow_const p_tilde').aemeasurable)
        (ae_of_all _ fun z k m hkm ↦ hG_tr_mono hkm z)
        (ae_of_all _ hG_tr_tend)
    have hmct_rpow :
        Tendsto (fun k : ℕ ↦ (∫⁻ z : ℂ, G_tr k z ^ p_tilde' ∂volume) ^ (1 / p_tilde')) atTop
          (𝓝 ((∫⁻ z : ℂ, G_pos z ^ p_tilde' ∂volume) ^ (1 / p_tilde'))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp hmct
    exact le_of_tendsto' hmct_rpow hN_k_bound
  refine ⟨hG_boch_meas, hG_pos_bound, ?_⟩
  -- Finally bound `eLpNorm G_boch (ENNReal.ofReal p_tilde') volume` by `hG_pos_bound`!
  have hp'_enn_ne0 : ENNReal.ofReal p_tilde' ≠ 0 := (ENNReal.ofReal_pos.mpr hp'_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'_enn_ne0 ENNReal.ofReal_ne_top hG_boch_meas,
    ENNReal.toReal_ofReal hp'_pos.le]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (by positivity)).trans hG_pos_bound
  exact ENNReal.rpow_le_rpow (hG_dom z) hp'_pos.le

/-- Adjoint / dual first-order Riesz potential operator
`R^* g (z) = ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ` with respect to a Borel measure `μ` on `ℂ`. -/
def adjointRieszPotentialOp (μ : Measure ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ

theorem adjointRieszPotentialOp_def (μ : Measure ℂ) (g : ℂ → ℂ) (z : ℂ) :
    adjointRieszPotentialOp μ g z = ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ := (rfl)

@[simp, grind =]
theorem adjointRieszPotentialOp_apply (μ : Measure ℂ) (g : ℂ → ℂ) (z : ℂ) :
    adjointRieszPotentialOp μ g z = ∫ x : ℂ, g x / (‖z - x‖ : ℂ) ∂μ := (rfl)

/-- **Counterexample to the `L^{s/2}(ℝ^2)` target exponent for `R^*`** (`arXiv:2303.17501v1`,
line 135): on the unit circle `μ = planarLipschitzBoundaryMeasure (ball (0 : ℂ) 1)` (which has
linear ball growth `μ(ball x ρ) ≤ M * ρ`), for `s = 3 ∈ (1, ∞)` and the constant function
`g = 1 ∈ L^3(μ)`, `adjointRieszPotentialOp μ g z` decays like `c / ‖z‖` as `‖z‖ → ∞` and
therefore fails to lie in `L^{3/2}(ℂ)` (the sharp target exponent is `2s = 6`, as proved in
`dual_rieszPotential_measure_eLpNorm_le`). -/
theorem not_dual_rieszPotential_maps_to_half_exp_unitCircle :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    let μ : Measure ℂ := planarLipschitzBoundaryMeasure Ω
    let g : ℂ → ℂ := fun _ ↦ 1
    IsFiniteMeasure μ ∧
      (∃ M : ℝ, 0 < M ∧ ∀ x : ℂ, ∀ ρ : ℝ, 0 < ρ → μ (ball x ρ) ≤ ENNReal.ofReal (M * ρ)) ∧
      MemLp g (ENNReal.ofReal 3) μ ∧
      ¬ MemLp (adjointRieszPotentialOp μ g) (ENNReal.ofReal (3 / 2 : ℝ)) volume := by
  intro Ω μ g
  have hΩ_lip : Ω.IsLipschitzDomain ℝ := by
    have heq : Ω = Complex.equivRealProdL2.symm '' ball (0 : WithLp 2 (ℝ × ℝ)) 1 := by
      ext z; simp only [Ω, mem_image, mem_ball, dist_zero_right]
      refine ⟨fun hz ↦ ⟨Complex.equivRealProdL2 z, ?_,
        Complex.equivRealProdL2.symm_apply_apply z⟩, ?_⟩
      · rwa [LinearIsometryEquiv.norm_map]
      · rintro ⟨w, hw, rfl⟩; rwa [LinearIsometryEquiv.norm_map]
    rw [heq]
    have : Nontrivial (WithLp 2 (ℝ × ℝ)) :=
      Module.nontrivial_of_finrank_pos
        (by rw [← Complex.equivRealProdL2.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
            norm_num)
    exact (TauCeti.isLipschitzDomainWith_ball 0 one_pos one_pos).isLipschitzDomain.image
      Complex.equivRealProdL2.symm.toAffineIsometryEquiv
  obtain ⟨hfin, M, hM_pos, hgrowth⟩ := planarLipschitzBoundaryMeasure_ball_le hΩ_lip isBounded_ball
  have hg_mem : MemLp g (ENNReal.ofReal 3) μ := memLp_const (1 : ℂ)
  refine ⟨hfin, ⟨M, hM_pos, fun x ρ hρ ↦ by simpa using hgrowth x ρ hρ⟩, hg_mem, ?_⟩
  -- Step 1: Lower bound `0 < μ (frontier Ω)` via `MeasureTheory.hausdorffMeasure_one_sphere`.
  have hfr_eq : frontier Ω = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  have hH1_ne0 : μ (frontier Ω) ≠ 0 := by
    intro h0
    dsimp only [μ] at h0
    rw [planarLipschitzBoundaryMeasure_def, Measure.restrict_apply_self, hfr_eq] at h0
    have hH_zero : μH[(1 : ℝ)] (sphere (0 : ℂ) 1) = 0 := by
      simpa using
        (Measure.euclideanHausdorffMeasure_eq_zero_iff (d := 1) (s := sphere (0 : ℂ) 1)).mp
          (by simpa using h0)
    rw [MeasureTheory.hausdorffMeasure_one_sphere (0 : ℂ) 1] at hH_zero
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi * 1) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos.ne' hH_zero
  have hμ_fin : μ (frontier Ω) < ⊤ := measure_lt_top μ (frontier Ω)
  let L_fr : ℝ := (μ (frontier Ω)).toReal
  have hL_pos : 0 < L_fr := ENNReal.toReal_pos hH1_ne0 hμ_fin.ne
  -- Step 2: Pointwise lower bound `L_fr / (2 * ‖z‖) ≤ ‖adjointRieszPotentialOp μ g z‖` for `‖z‖ >
  -- 2`.
  have hpt_lower : ∀ z : ℂ, z ∈ (closedBall (0 : ℂ) 2)ᶜ →
      ENNReal.ofReal (L_fr / 2) * ‖z‖ₑ ^ (-1 : ℝ) ≤ ‖adjointRieszPotentialOp μ g z‖ₑ := by
    intro z hz
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hint_real : Integrable (fun x : ℂ ↦ ‖z - x‖⁻¹) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable) ?_
      dsimp only [μ]
      rw [planarLipschitzBoundaryMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [hfr_eq, mem_sphere_zero_iff_norm] at hx
      have hge1 : 1 ≤ ‖z - x‖ := by
        have htr := norm_sub_norm_le z x
        rw [hx] at htr; linarith
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_le_one_of_one_le₀ hge1
    have hre_eq : (adjointRieszPotentialOp μ g z).re = ∫ x : ℂ, ‖z - x‖⁻¹ ∂μ := by
      rw [adjointRieszPotentialOp_apply]
      have hcongr : (fun x : ℂ ↦ g x / (‖z - x‖ : ℂ)) = fun x : ℂ ↦ ((‖z - x‖⁻¹ : ℝ) : ℂ) := by
        ext x; dsimp [g]; rw [one_div, Complex.ofReal_inv]
      rw [hcongr]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_re] using
        congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hint_real)
    have hlow_int : L_fr / (2 * ‖z‖) ≤ ∫ x : ℂ, ‖z - x‖⁻¹ ∂μ := by
      have hconst_int : Integrable (fun _ : ℂ ↦ (2 * ‖z‖)⁻¹) μ := integrable_const _
      have hle_ae : (fun _ : ℂ ↦ (2 * ‖z‖)⁻¹) ≤ᵐ[μ] fun x : ℂ ↦ ‖z - x‖⁻¹ := by
        dsimp only [μ]
        rw [EventuallyLE, planarLipschitzBoundaryMeasure_def,
          ae_restrict_iff' isClosed_frontier.measurableSet]
        refine Eventually.of_forall fun x hx ↦ ?_
        rw [hfr_eq, mem_sphere_zero_iff_norm] at hx
        have hle2 : ‖z - x‖ ≤ 2 * ‖z‖ := by
          calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le z x
            _ = ‖z‖ + 1 := by rw [hx]
            _ ≤ 2 * ‖z‖ := by linarith
        have hpos_zx : 0 < ‖z - x‖ := by
          have htr := norm_sub_norm_le z x
          rw [hx] at htr; linarith
        exact inv_anti₀ hpos_zx hle2
      calc L_fr / (2 * ‖z‖)
          = (2 * ‖z‖)⁻¹ * μ.real univ := by
            dsimp only [L_fr, μ]
            rw [Measure.real, planarLipschitzBoundaryMeasure_def, Measure.restrict_apply_univ,
              Measure.restrict_apply_self]
            ring
        _ = ∫ _ : ℂ, (2 * ‖z‖)⁻¹ ∂μ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x : ℂ, ‖z - x‖⁻¹ ∂μ := integral_mono_ae hconst_int hint_real hle_ae
    have hnorm_ge : L_fr / (2 * ‖z‖) ≤ ‖adjointRieszPotentialOp μ g z‖ :=
      hlow_int.trans (hre_eq ▸ Complex.re_le_norm _)
    calc ENNReal.ofReal (L_fr / 2) * ‖z‖ₑ ^ (-1 : ℝ)
        = ENNReal.ofReal (L_fr / (2 * ‖z‖)) := by
          rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hz_pos,
            Real.rpow_neg_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ‖adjointRieszPotentialOp μ g z‖ := ENNReal.ofReal_le_ofReal hnorm_ge
      _ = ‖adjointRieszPotentialOp μ g z‖ₑ := ofReal_norm _
  -- Step 3: Exterior `L^{3/2}` integral diverges since `-(3/2) ≥ -2` in dimension `2`.
  intro hmem
  have hnot_int : ¬ IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-(3 / 2 : ℝ)))
    (closedBall (0 : ℂ) 2)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_two,
      Complex.finrank_real_complex]
    norm_num
  have hlinf : (∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ,
      ‖adjointRieszPotentialOp μ g z‖ₑ ^ (3 / 2 : ℝ) ∂volume) = ⊤ := by
    have hlow_lint :
        ENNReal.ofReal ((L_fr / 2) ^ (3 / 2 : ℝ)) *
          (∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ, ‖z‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume) ≤
        ∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ,
          ‖adjointRieszPotentialOp μ g z‖ₑ ^ (3 / 2 : ℝ) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_closedBall.compl fun z hz ↦ ?_
      have hr := ENNReal.rpow_le_rpow (hpt_lower z hz) (by positivity : (0 : ℝ) ≤ 3 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.rpow_mul, show (-1 : ℝ) * (3 / 2) = -(3 / 2) by ring] at hr
      exact hr
    have htail_top : (∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ, ‖z‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume) = ⊤ := by
      by_contra hne_top
      apply hnot_int
      refine ⟨((continuous_norm.aemeasurable.pow_const _).aestronglyMeasurable).restrict, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ, ‖‖z‖ ^ (-(3 / 2 : ℝ))‖ₑ ∂volume) =
          ∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ, ‖z‖ₑ ^ (-(3 / 2 : ℝ)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_closedBall.compl fun z hz ↦ ?_
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
        have hz_pos : 0 < ‖z‖ := by linarith
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm z,
          ENNReal.ofReal_rpow_of_pos hz_pos]
      rw [heq]
      exact lt_top_iff_ne_top.mpr hne_top
    rw [htail_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'] at hlow_lint
    exact top_le_iff.mp hlow_lint
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
    hmem.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at hlt
  have hsub_le : (∫⁻ z : ℂ in (closedBall (0 : ℂ) 2)ᶜ,
      ‖adjointRieszPotentialOp μ g z‖ₑ ^ (3 / 2 : ℝ) ∂volume) ≤
      ∫⁻ z : ℂ, ‖adjointRieszPotentialOp μ g z‖ₑ ^ (3 / 2 : ℝ) ∂volume :=
    setLIntegral_le_lintegral _ _
  rw [hlinf, top_le_iff] at hsub_le
  rw [hsub_le, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2303_17501
