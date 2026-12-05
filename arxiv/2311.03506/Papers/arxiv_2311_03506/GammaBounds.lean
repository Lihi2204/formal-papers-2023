module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Special-Function Bounds and Euclidean Ball Volumes

This module establishes the Gamma-function inequalities and Euclidean ball/sphere normalization
identities used throughout the formalization of Bobkov and Volzone (`arXiv:2311.03506`):

* `unitBallVolume`: the `n`-dimensional Euclidean unit-ball volume formula
  `ωₙ = π ^ (n / 2) / ((n / 2) * Γ(n / 2))`, linked to `MeasureTheory.volume` and
  `TauCeti.toSphere_volume_apply_univ`;
* `wendel_gamma_le` and `wendel_gamma_sub_half_le`: Wendel's inequality
  `Γ(x + 1/2) ≤ Γ(x) √x` (`x > 0`) and its corollary `Γ(x - 1/2) ≤ (2 / √x) Γ(x)` (`x ≥ 1`);
* `gautschi_gamma_ratio`: Gautschi's two-sided ratio inequality
  `√x < Γ(x + 1) / Γ(x + 1/2) < √(x + 1)` (`x > 0`);
* `batir_gamma_bounds` and `batir_gamma_ratio_le`: Batir's two-sided Stirling-type bounds
  `√(2 e) (x / e)^x ≤ Γ(x + 1/2) ≤ √(2 π) (x / e)^x` (`x ≥ 1/2`) and the shifted ratio estimate;
* `cauchy_gamma_ratio_ge_half`: the lower bound
  `Γ(α - n / 2)² / (Γ(α - n) Γ(α)) ≥ 1 / 2` for `α ≥ max (n + 1) (n²)`.

## Main declarations

* `Papers.arxiv_2311_03506.unitBallVolume`
* `Papers.arxiv_2311_03506.unitBallVolume_eq_volume_real_ball`
* `Papers.arxiv_2311_03506.sphereArea_eq_toSphere_volume_real_univ`
* `Papers.arxiv_2311_03506.wendel_gamma_le`
* `Papers.arxiv_2311_03506.gautschi_gamma_ratio`
* `Papers.arxiv_2311_03506.batir_gamma_bounds`
* `Papers.arxiv_2311_03506.cauchy_gamma_ratio_ge_half`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`):
  - Eq. `\eqref{volumeball}` (`unitBallVolume`)
  - Eq. `\eqref{marginaldistrsphere}` coefficient (`unitBallVolume_ratio`)
  - Section `\ref{POINCARE AND ISOPERIMETRY}` Wendel inequality (`wendel_gamma_le`)
  - Lemma `\ref{lemmaboundcauchy}`, Eqs. `\eqref{boundratiogamma}` and Gautschi's inequality
    (`gautschi_gamma_ratio`, `cauchy_gamma_ratio_ge_half`)
  - Section `\ref{LARGE DEVIATIONS}`, Eq. `\eqref{Batir}` (`batir_gamma_bounds`,
    `batir_gamma_ratio_le`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace Papers.arxiv_2311_03506

/-! ### Euclidean unit-ball volume and sphere surface area -/

/-- The `n`-dimensional Euclidean unit ball volume
`ωₙ = π ^ (n / 2) / ((n / 2) * Γ(n / 2))` for `n ≥ 1` (and `1` at `n = 0`). -/
def unitBallVolume (n : ℕ) : ℝ :=
  if n = 0 then 1
  else Real.pi ^ ((n : ℝ) / 2) / (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))

/-- Definitional unfolding of `unitBallVolume` for positive dimension. -/
theorem unitBallVolume_of_pos {n : ℕ} (hn : 1 ≤ n) :
    unitBallVolume n =
      Real.pi ^ ((n : ℝ) / 2) / (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
  simp [unitBallVolume, show n ≠ 0 by omega]

/-- `unitBallVolume n` is strictly positive for every `n : ℕ`. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [unitBallVolume]
  · rw [unitBallVolume_of_pos hn]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact div_pos (rpow_pos_of_pos pi_pos _)
      (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity)))

/-- For every `n : ℕ`, `unitBallVolume n` equals the Lebesgue volume of the open unit ball in
`EuclideanSpace ℝ (Fin n)`. -/
theorem unitBallVolume_eq_volume_real_ball (n : ℕ) :
    unitBallVolume n =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    simp [unitBallVolume, Measure.real, huniv, volume_euclideanSpace_eq_dirac]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), unitBallVolume_of_pos hn]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpi : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul pi_pos.le]
      ring_nf
    have hgam : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
      Gamma_add_one (by positivity)
    rw [hpi, hgam]

/-- For `n ≥ 1`, `n * unitBallVolume n` equals the surface area of the unit sphere in
`EuclideanSpace ℝ (Fin n)`. -/
theorem sphereArea_eq_toSphere_volume_real_univ {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * unitBallVolume n =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity), unitBallVolume_of_pos hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgam : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hn'.ne', hgam]

/-- Normalization ratio `(n * ωₙ) / (2 * n * ω_{2n}) = Γ(n) / (π^{n/2} Γ(n/2))` for `n ≥ 1`. -/
theorem unitBallVolume_ratio {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * unitBallVolume n) / (2 * (n : ℝ) * unitBallVolume (2 * n)) =
      Real.Gamma n / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n : 1 ≤ 2 * n := by omega
  rw [unitBallVolume_of_pos hn, unitBallVolume_of_pos h2n]
  push_cast
  have hhalf : 2 * (n : ℝ) / 2 = (n : ℝ) := by ring
  have hpi : Real.pi ^ (n : ℝ) = Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
    rw [← rpow_add pi_pos]
    congr 1
    ring
  rw [hhalf, hpi]
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hg1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (n : ℝ) ≠ 0 := (Gamma_pos_of_pos hn').ne'
  field_simp [hn'.ne', hpi_ne, hg1, hg2]

/-! ### Wendel and Gautschi inequalities -/

/-- Strict midpoint log-convexity of `Real.Gamma` at step `1 / 2`:
`Γ(x + 1/2) < Γ(x) √x` for every `x > 0`. -/
theorem wendel_gamma_lt {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) < Real.Gamma x * Real.sqrt x := by
  have hx1 : 0 < x + 1 := by linarith
  have hxh : 0 < x + 1 / 2 := by linarith
  have hbin0 := Real.log_Gamma_eq_binetMu hx
  have hbin1 := Real.log_Gamma_eq_binetMu hx1
  have hbinh := Real.log_Gamma_eq_binetMu hxh
  have hgam1 : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
    rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']
  have hmu_pos : 0 < Real.binetMu x + Real.binetMu (x + 1) - 2 * Real.binetMu (x + 1 / 2) := by
    rw [Real.binetMu_def, Real.binetMu_def, Real.binetMu_def,
      ← integral_add (Real.integrableOn_binetKernel_mul_exp hx)
        (Real.integrableOn_binetKernel_mul_exp hx1),
      ← integral_const_mul]
    have hsub_eq :
        (∫ a in Ioi (0 : ℝ),
          Real.binetKernel a * Real.exp (-x * a) +
            Real.binetKernel a * Real.exp (-(x + 1) * a)) -
          ∫ a in Ioi (0 : ℝ),
            (2 : ℝ) * (Real.binetKernel a * Real.exp (-(x + 1 / 2) * a)) =
        ∫ t in Ioi (0 : ℝ),
          Real.binetKernel t * Real.exp (-(x + 1) * t) *
            (Real.exp (t / 2) - 1) ^ 2 := by
      rw [← integral_sub
        (f := fun a ↦ Real.binetKernel a * Real.exp (-x * a) +
          Real.binetKernel a * Real.exp (-(x + 1) * a))
        ((Real.integrableOn_binetKernel_mul_exp hx).add
          (Real.integrableOn_binetKernel_mul_exp hx1))
        ((Real.integrableOn_binetKernel_mul_exp hxh).const_mul 2)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have he4 : Real.exp (-(x + 1) * t) * Real.exp (t / 2) = Real.exp (-(x + 1 / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he5 : Real.exp (-(x + 1) * t) * Real.exp (t / 2) ^ 2 = Real.exp (-x * t) := by
        rw [sq, ← mul_assoc, he4, ← Real.exp_add]; congr 1; ring
      linear_combination Real.binetKernel t * (-he5 + 2 * he4)
    rw [hsub_eq]
    have hint_pos : IntegrableOn
        (fun t : ℝ ↦ Real.binetKernel t * Real.exp (-(x + 1) * t) *
          (Real.exp (t / 2) - 1) ^ 2) (Ioi 0) := by
      refine (((Real.integrableOn_binetKernel_mul_exp hx).add
        (Real.integrableOn_binetKernel_mul_exp hx1)).sub
        ((Real.integrableOn_binetKernel_mul_exp hxh).const_mul 2)).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.sub_apply, Pi.add_apply]
      have he4 : Real.exp (-(x + 1) * t) * Real.exp (t / 2) = Real.exp (-(x + 1 / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he5 : Real.exp (-(x + 1) * t) * Real.exp (t / 2) ^ 2 = Real.exp (-x * t) := by
        rw [sq, ← mul_assoc, he4, ← Real.exp_add]; congr 1; ring
      linear_combination Real.binetKernel t * (-he5 + 2 * he4)
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ Real.binetKernel t * Real.exp (-(x + 1) * t) *
          (Real.exp (t / 2) - 1) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (mul_nonneg (Real.binetKernel_pos ht).le (exp_pos _).le) (sq_nonneg _)
    rw [integral_pos_iff_support_of_nonneg_ae hae_nn hint_pos]
    have hsupp : Function.support
        (fun t : ℝ ↦ Real.binetKernel t * Real.exp (-(x + 1) * t) *
          (Real.exp (t / 2) - 1) ^ 2) ∩ Ioi 0 = Ioi 0 := by
      refine Set.inter_eq_right.mpr fun t ht ↦ ?_
      have hk := Real.binetKernel_pos ht
      have hne : Real.exp (t / 2) - 1 ≠ 0 := by
        have : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith [ht.out])
        linarith
      exact (mul_pos (mul_pos hk (exp_pos _)) (sq_pos_of_ne_zero hne)).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi, hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hmain : 2 * ((x + 1 / 2 - 1 / 2) * Real.log (x + 1 / 2) - (x + 1 / 2)) ≤
      ((x - 1 / 2) * Real.log x - x) + ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1)) := by
    let φ : ℝ → ℝ := fun u ↦ (u - 1 / 2) * Real.log u - u
    let φ' : ℝ → ℝ := fun u ↦ Real.log u - 1 / (2 * u)
    have hφ_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt φ (φ' u) u := by
      intro u hu
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * Real.log s)
          (1 * Real.log u + (u - 1 / 2) * u⁻¹) u :=
        ((hasDerivAt_id u).sub_const (1 / 2)).mul (Real.hasDerivAt_log hu.ne')
      refine (h1.sub (hasDerivAt_id u)).congr_deriv ?_
      dsimp only [φ']
      field_simp [hu.ne']
      ring
    have hφ'_mono : ∀ {u v : ℝ}, 0 < u → u ≤ v → φ' u ≤ φ' v := by
      intro u v hu huv
      dsimp only [φ']
      have hlog_le : Real.log u ≤ Real.log v := Real.log_le_log hu huv
      have hinv_le : 1 / (2 * v) ≤ 1 / (2 * u) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    let ψ : ℝ → ℝ := fun t ↦ φ (x + 1 / 2 + t) + φ (x + 1 / 2 - t)
    let ψ' : ℝ → ℝ := fun t ↦ φ' (x + 1 / 2 + t) - φ' (x + 1 / 2 - t)
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hu1 : 0 < x + 1 / 2 + t := by linarith [ht.1]
      have hu2 : 0 < x + 1 / 2 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ φ (x + 1 / 2 + s)) (φ' (x + 1 / 2 + t) * 1) t :=
        (hφ_deriv hu1).comp t ((hasDerivAt_id t).const_add (x + 1 / 2))
      have hd2 : HasDerivAt (fun s : ℝ ↦ φ (x + 1 / 2 - s)) (φ' (x + 1 / 2 - t) * (-1)) t :=
        (hφ_deriv hu2).comp t ((hasDerivAt_id t).const_sub (x + 1 / 2))
      refine (hd1.add hd2).congr_deriv ?_
      dsimp only [ψ']
      ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hψ_deriv t ht').deriv]
        dsimp only [ψ']
        have hle := hφ'_mono (u := x + 1 / 2 - t) (v := x + 1 / 2 + t)
          (by linarith [ht'.2]) (by linarith [ht'.1])
        linarith)
    have hv := hmono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hv0 : ψ 0 = 2 * ((x + 1 / 2 - 1 / 2) * Real.log (x + 1 / 2) - (x + 1 / 2)) := by
      dsimp only [ψ, φ]
      simp only [add_zero, sub_zero]
      ring
    have hv1 : ψ (1 / 2) =
        ((x - 1 / 2) * Real.log x - x) + ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1)) := by
      dsimp only [ψ, φ]
      have h1 : x + 1 / 2 + 1 / 2 = x + 1 := by ring
      have h2 : x + 1 / 2 - 1 / 2 = x := by ring
      rw [h1, h2]; ring
    linarith [hv, hv0, hv1]
  have hsqrt : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
    rw [log_sqrt hx.le]; ring
  have hlog : Real.log (Real.Gamma (x + 1 / 2)) < Real.log (Real.Gamma x * Real.sqrt x) := by
    rw [log_mul (Gamma_pos_of_pos hx).ne' (sqrt_pos.mpr hx).ne', hsqrt]
    linarith [hbin0, hbin1, hbinh, hgam1, hmu_pos, hmain]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_log (Gamma_pos_of_pos hxh),
    exp_log (mul_pos (Gamma_pos_of_pos hx) (sqrt_pos.mpr hx))] at hexp

/-- **Wendel's inequality**: `Γ(x + 1/2) ≤ Γ(x) √x` for every `x > 0`. -/
theorem wendel_gamma_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ≤ Real.Gamma x * Real.sqrt x :=
  (wendel_gamma_lt hx).le

/-- Corollary of Wendel's inequality: `Γ(x - 1/2) ≤ (2 / √x) Γ(x)` for `x ≥ 1`. -/
theorem wendel_gamma_sub_half_le {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma (x - 1 / 2) ≤ 2 / Real.sqrt x * Real.Gamma x := by
  have hx0 : 0 < x := by linarith
  have hxhalf : 0 < x - 1 / 2 := by linarith
  have hstep : Real.Gamma (x + 1 / 2) = (x - 1 / 2) * Real.Gamma (x - 1 / 2) := by
    have heq : x + 1 / 2 = (x - 1 / 2) + 1 := by ring
    rw [heq, Gamma_add_one hxhalf.ne']
  have hw := wendel_gamma_le hx0
  rw [hstep] at hw
  have h1 : Real.Gamma (x - 1 / 2) ≤ Real.sqrt x / (x - 1 / 2) * Real.Gamma x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hxhalf]
    linarith
  have h2 : Real.sqrt x / (x - 1 / 2) ≤ 2 / Real.sqrt x := by
    rw [div_le_div_iff₀ hxhalf (sqrt_pos.mpr hx0), mul_self_sqrt hx0.le]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Gamma_pos_of_pos hx0).le)

/-- **Gautschi's inequality**: `√x < Γ(x + 1) / Γ(x + 1/2) < √(x + 1)` for every `x > 0`. -/
theorem gautschi_gamma_ratio {x : ℝ} (hx : 0 < x) :
    Real.sqrt x < Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + 1 / 2) < Real.sqrt (x + 1) := by
  have hxh : 0 < x + 1 / 2 := by linarith
  have hgam_half : 0 < Real.Gamma (x + 1 / 2) := Gamma_pos_of_pos hxh
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hgam_half, Gamma_add_one hx.ne']
    have hw := wendel_gamma_lt hx
    have hsq : Real.sqrt x * Real.sqrt x = x := mul_self_sqrt hx.le
    calc
      Real.sqrt x * Real.Gamma (x + 1 / 2) < Real.sqrt x * (Real.Gamma x * Real.sqrt x) :=
        mul_lt_mul_of_pos_left hw (sqrt_pos.mpr hx)
      _ = (Real.sqrt x * Real.sqrt x) * Real.Gamma x := by ring
      _ = x * Real.Gamma x := by rw [hsq]
  · rw [div_lt_iff₀ hgam_half]
    have hw := wendel_gamma_lt hxh
    have htmp : Real.Gamma (x + 1) < Real.Gamma (x + 1 / 2) * Real.sqrt (x + 1 / 2) := by
      rwa [show (x + 1 / 2) + 1 / 2 = x + 1 by ring] at hw
    have hrt : Real.sqrt (x + 1 / 2) ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
    calc
      Real.Gamma (x + 1) < Real.Gamma (x + 1 / 2) * Real.sqrt (x + 1 / 2) := htmp
      _ ≤ Real.Gamma (x + 1 / 2) * Real.sqrt (x + 1) :=
        mul_le_mul_of_nonneg_left hrt hgam_half.le
      _ = Real.sqrt (x + 1) * Real.Gamma (x + 1 / 2) := mul_comm _ _

/-! ### Batir's two-sided Gamma inequality -/

private theorem log_one_add_le_rational {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / (2 * (1 + t)) := by
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / (2 * (1 + u)) - Real.log (1 + u))
        (s ^ 2 / (2 * (1 + s) ^ 2)) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u)) 2 s := by
      simpa using ((hasDerivAt_id s).const_add 1).const_mul 2
    have hquot := HasDerivAt.div hnum hden (by positivity)
    have hlog := ((hasDerivAt_id s).const_add 1).log h1s.ne'
    refine ((hasDerivAt_id s).sub hquot |>.sub hlog).congr_deriv ?_
    simp only [id]
    field_simp [h1s.ne']
    ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hderiv s (interior_subset hs)).deriv]
      positivity)
  have hval := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one,
    zero_div, sub_self, log_one] at hval
  linarith

private theorem log_one_add_ge_rational {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - 2 * u / (2 + u))
        (s ^ 2 / ((1 + s) * (2 + s) ^ 2)) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have h2s : 0 < 2 + s := by linarith [hs.1]
    have hlog := ((hasDerivAt_id s).const_add 1).log h1s.ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    have hden : HasDerivAt (fun u : ℝ ↦ 2 + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add 2
    have hquot := HasDerivAt.div hnum hden h2s.ne'
    refine (hlog.sub hquot).congr_deriv ?_
    simp only [id]
    field_simp [h1s.ne', h2s.ne']
    ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' := interior_subset hs
      have h1s : 0 < 1 + s := by linarith [hs'.1]
      have h2s : 0 < 2 + s := by linarith [hs'.1]
      rw [(hderiv s hs').deriv]
      positivity)
  have hval := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [add_zero, log_one, mul_zero, zero_div, sub_self] at hval
  linarith

/-- Upper bound in Batir's inequality (`x > 0`):
`Γ(x + 1/2) ≤ √(2 π) (x / e)^x`. -/
theorem batir_gamma_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ≤ Real.sqrt (2 * Real.pi) * (x / Real.exp 1) ^ x := by
  have hxh : 0 < x + 1 / 2 := by linarith
  have hbinet := Real.log_Gamma_eq_binetMu hxh
  have hmu := Real.binetMu_lt_inv_twelve_mul hxh
  have ht : 0 ≤ 1 / (2 * x) := by positivity
  have hlog_rat := log_one_add_le_rational ht
  have h1t : 1 + 1 / (2 * x) = (x + 1 / 2) / x := by field_simp [hx.ne']
  have hlog_split : Real.log (x + 1 / 2) = Real.log x + Real.log (1 + 1 / (2 * x)) := by
    rw [h1t, log_div hxh.ne' hx.ne']
    ring
  have halg : x * Real.log (1 + 1 / (2 * x)) - 1 / 2 + Real.binetMu (x + 1 / 2) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_rat hx.le
    have hsimp1 : x * (1 / (2 * x) - (1 / (2 * x)) ^ 2 / (2 * (1 + 1 / (2 * x)))) - 1 / 2 =
        -(1 / (4 * (2 * x + 1))) := by
      field_simp [hx.ne', (by positivity : (2 * x + 1) ≠ 0)]
      ring
    have hsimp2 : 1 / (12 * (x + 1 / 2)) = 1 / (6 * (2 * x + 1)) := by
      field_simp [(by positivity : (2 * x + 1) ≠ 0)]
      ring
    have hfrac : 1 / (6 * (2 * x + 1)) ≤ 1 / (4 * (2 * x + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linear_combination hmul + hsimp1 + hsimp2 + hfrac + hmu.le
  have hlog_goal : Real.log (Real.Gamma (x + 1 / 2)) ≤
      Real.log (Real.sqrt (2 * Real.pi) * (x / Real.exp 1) ^ x) := by
    have hrhs : Real.log (Real.sqrt (2 * Real.pi) * (x / Real.exp 1) ^ x) =
        Real.log (2 * Real.pi) / 2 + x * (Real.log x - 1) := by
      rw [log_mul (sqrt_pos.mpr (by positivity)).ne' (rpow_pos_of_pos (by positivity) _).ne',
        log_sqrt (by positivity), log_rpow (by positivity), log_div hx.ne' (exp_pos 1).ne', log_exp]
    rw [hrhs, hbinet, hlog_split]
    linarith
  have hexp := exp_le_exp.mpr hlog_goal
  rwa [exp_log (Gamma_pos_of_pos hxh),
    exp_log (mul_pos (sqrt_pos.mpr (by positivity)) (rpow_pos_of_pos (by positivity) _))] at hexp

private theorem binetMu_antitoneOn : AntitoneOn Real.binetMu (Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hle
  rw [Real.binetMu_def, Real.binetMu_def]
  refine setIntegral_mono_on (Real.integrableOn_binetKernel_mul_exp hw₂)
    (Real.integrableOn_binetKernel_mul_exp hw₁) measurableSet_Ioi fun t ht ↦ ?_
  have hk := (Real.binetKernel_pos ht).le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.out])) hk

private theorem trigamma_half_add_le_inv {u : ℝ} (hu : 0 < u) :
    Real.polygamma 1 (u + 1 / 2) ≤ 1 / u := by
  have hy : 0 < u + 1 / 2 := by linarith
  have hsum := Real.hasSum_polygamma (m := 1) le_rfl (x := u + 1 / 2)
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have htele : HasSum (fun k : ℕ ↦ 1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ))) (1 / u) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ k ∈ Finset.range N, (1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ))) =
            1 / u - 1 / (u + (N : ℝ)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (u + (N : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hlim
    · intro k
      have hk1 : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2 : 0 < u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hk1 (by push_cast; linarith)
  refine hasSum_le (fun k ↦ ?_) hsum htele
  have hk0 : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : 0 < u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm : (-1 : ℝ) ^ (1 + 1) * ((1).factorial : ℝ) / (u + 1 / 2 + (k : ℝ)) ^ (1 + 1) =
      1 / (u + (k : ℝ) + 1 / 2) ^ 2 := by
    norm_num
    ring_nf
  have hdiff : 1 / (u + (k : ℝ)) - 1 / (u + ((k + 1 : ℕ) : ℝ)) =
      1 / ((u + (k : ℝ)) * (u + (k : ℝ) + 1)) := by
    push_cast
    field_simp [hk0.ne', hk1.ne']
    ring
  rw [hterm, hdiff]
  exact one_div_le_one_div_of_le (mul_pos hk0 (by linarith)) (by nlinarith)

/-- Lower bound in Batir's inequality (`x ≥ 1/2`):
`√(2 e) (x / e)^x ≤ Γ(x + 1/2)`. -/
theorem batir_gamma_ge {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x ≤ Real.Gamma (x + 1 / 2) := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + 1 / 2 := by linarith
  have htarget : Real.log (Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x) =
      1 / 2 + Real.log 2 / 2 + x * (Real.log x - 1) := by
    rw [log_mul (sqrt_pos.mpr (by positivity)).ne' (rpow_pos_of_pos (by positivity) _).ne',
      log_sqrt (by positivity), log_mul two_ne_zero (exp_pos 1).ne', log_exp,
      log_rpow (by positivity), log_div hx0.ne' (exp_pos 1).ne', log_exp]
    ring
  have hlog_ge : 1 / 2 + Real.log 2 / 2 ≤
      Real.log (Real.Gamma (x + 1 / 2)) - x * Real.log x + x := by
    by_cases hx1 : x ≤ 1
    · let g : ℝ → ℝ := fun u ↦ Real.log (Real.Gamma (u + 1 / 2)) - u * Real.log u + u
      let g' : ℝ → ℝ := fun u ↦ Real.digamma (u + 1 / 2) - Real.log u
      have hgd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u := by
        intro u hu
        have hu0 : 0 < u := hu
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (s + 1 / 2)))
            (Real.digamma (u + 1 / 2)) u := by
          have hd := Real.hasDerivAt_log_Gamma (x := u + 1 / 2)
            (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
          have hc := hd.comp u ((hasDerivAt_id u).add_const (1 / 2))
          exact hc.congr_deriv (by ring)
        have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s)
            (1 * Real.log u + u * (1 / u)) u :=
          (hasDerivAt_id u).mul ((hasDerivAt_id u).log hu0.ne')
        refine ((h1.sub h2).add (hasDerivAt_id u)).congr_deriv ?_
        simp only [g']
        field_simp [hu0.ne']
        ring
      have hg'd : ∀ u ∈ Ioi (0 : ℝ),
          HasDerivAt g' (Real.polygamma 1 (u + 1 / 2) - 1 / u) u := by
        intro u hu
        have hu0 : 0 < u := hu
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.digamma (s + 1 / 2))
            (Real.polygamma 1 (u + 1 / 2)) u := by
          have hd : HasDerivAt (Real.polygamma 0)
              (deriv (Real.polygamma 0) (u + 1 / 2)) (u + 1 / 2) :=
            (Real.differentiableAt_polygamma 0
              (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).hasDerivAt
          have hc := hd.comp u ((hasDerivAt_id u).add_const (1 / 2))
          have hfn : (Real.polygamma 0 ∘ fun x : ℝ ↦ id x + 1 / 2) =
              fun s ↦ Real.digamma (s + 1 / 2) := by
            ext s; simp [Real.polygamma_zero]
          rw [hfn] at hc
          refine hc.congr_deriv ?_
          rw [show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero,
            Real.polygamma_one]
          ring
        have h2 : HasDerivAt Real.log (1 / u) u := by
          simpa [one_div] using (hasDerivAt_id u).log hu0.ne'
        exact h1.sub h2
      have hg'_anti : AntitoneOn g' (Ioi 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
          (fun u hu ↦ (hg'd u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hg'd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_)
        have hu' : 0 < u := interior_subset hu
        rw [(hg'd u hu').deriv]
        linarith [trigamma_half_add_le_inv hu']
      have hg_half : g (1 / 2) = 1 / 2 + Real.log 2 / 2 := by
        simp only [g]
        norm_num [Real.Gamma_one, Real.log_one]
        rw [one_div, Real.log_inv]
        ring
      have hg_one : 1 / 2 + Real.log 2 / 2 ≤ g 1 := by
        simp only [g]
        norm_num [Real.log_one]
        have hgam32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
          ring
        rw [hgam32, log_div (sqrt_pos.mpr pi_pos).ne' two_ne_zero, log_sqrt pi_pos.le]
        have hpi4 : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hprod8 : (8 : ℝ) < Real.exp 1 * Real.pi := by nlinarith
        have hlog8 : 3 * Real.log 2 < 1 + Real.log Real.pi := by
          have h1 : Real.log ((2 : ℝ) ^ 3) < Real.log (Real.exp 1 * Real.pi) :=
            Real.log_lt_log (by norm_num) (by norm_num at hprod8 ⊢; linarith)
          rw [Real.log_pow, Real.log_mul (exp_pos 1).ne' pi_ne_zero, Real.log_exp] at h1
          push_cast at h1
          linarith
        linarith
      rcases eq_or_lt_of_le hx with rfl | hx_gt
      · change 1 / 2 + Real.log 2 / 2 ≤ g (1 / 2)
        linarith [hg_half]
      rcases eq_or_lt_of_le hx1 with rfl | hx_lt
      · exact hg_one
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hx_gt
        (fun u hu ↦
          (hgd u (lt_of_lt_of_le (by norm_num)
            (Set.mem_Icc.mp hu).1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hgd u (lt_trans (by norm_num) (Set.mem_Ioo.mp hu).1))
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hx_lt
        (fun u hu ↦
          (hgd u (lt_of_lt_of_le hx0 (Set.mem_Icc.mp hu).1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hgd u (lt_trans hx0 (Set.mem_Ioo.mp hu).1))
      rcases Set.mem_Ioo.mp hc₁ with ⟨hc₁_lo, hc₁_hi⟩
      rcases Set.mem_Ioo.mp hc₂ with ⟨hc₂_lo, hc₂_hi⟩
      have hc₁_pos : 0 < c₁ := lt_trans (by norm_num) hc₁_lo
      have hc₂_pos : 0 < c₂ := lt_trans hx0 hc₂_lo
      have hg'_le : g' c₂ ≤ g' c₁ :=
        hg'_anti hc₁_pos hc₂_pos (by linarith)
      have hs1 : g x - g (1 / 2) = g' c₁ * (x - 1 / 2) :=
        (div_eq_iff (by linarith)).mp hslope₁.symm
      have hs2 : g 1 - g x = g' c₂ * (1 - x) :=
        (div_eq_iff (by linarith)).mp hslope₂.symm
      have hpos_prod : 0 ≤ (1 - x) * (x - 1 / 2) := mul_nonneg (by linarith) (by linarith)
      have hmul_ineq : (x - 1 / 2) * (g 1 - g x) ≤ (1 - x) * (g x - g (1 / 2)) := by
        rw [hs1, hs2]
        nlinarith
      have hcomb : (1 - x) * g (1 / 2) + (x - 1 / 2) * g 1 ≤ (1 / 2) * g x := by
        linarith
      have hw : (1 / 2 : ℝ) * (1 / 2 + Real.log 2 / 2) ≤
          (1 - x) * g (1 / 2) + (x - 1 / 2) * g 1 := by
        nlinarith [hg_half, hg_one]
      change 1 / 2 + Real.log 2 / 2 ≤ g x
      linarith
    · push Not at hx1
      have hbinet := Real.log_Gamma_eq_binetMu hxh
      have h1t : 1 + 1 / (2 * x) = (x + 1 / 2) / x := by field_simp [hx0.ne']
      have hlog_split : Real.log (x + 1 / 2) = Real.log x + Real.log (1 + 1 / (2 * x)) := by
        rw [h1t, log_div hxh.ne' hx0.ne']
        ring
      by_cases hx32 : x ≤ 3 / 2
      · have hmu_ge : Real.binetMu 2 ≤ Real.binetMu (x + 1 / 2) :=
          binetMu_antitoneOn (Set.mem_Ioi.mpr hxh) (Set.mem_Ioi.mpr two_pos) (by linarith)
        have hmu2 : Real.binetMu 2 = 2 - (3 / 2 : ℝ) * Real.log 2 - Real.log (2 * Real.pi) / 2 := by
          have hb2 := Real.log_Gamma_eq_binetMu two_pos
          norm_num [Real.Gamma_two, Real.log_one] at hb2
          linarith
        have hrat := log_one_add_ge_rational (t := 1 / (2 * x)) (by positivity)
        have hmul : 2 / 5 ≤ x * Real.log (1 + 1 / (2 * x)) := by
          have hm := mul_le_mul_of_nonneg_left hrat hx0.le
          have halg1 : x * (2 * (1 / (2 * x)) / (2 + 1 / (2 * x))) = 2 * x / (4 * x + 1) := by
            field_simp [hx0.ne', (by positivity : (4 * x + 1) ≠ 0)]
            ring
          have halg2 : 2 / 5 ≤ 2 * x / (4 * x + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          linarith
        have hlog2_lt : Real.log 2 < 7 / 10 := by
          linarith [Real.log_two_lt_d9]
        rw [hbinet, hlog_split]
        linarith
      · push Not at hx32
        have hmu_pos := (Real.binetMu_pos hxh).le
        have hrat := log_one_add_ge_rational (t := 1 / (2 * x)) (by positivity)
        have hmul : 3 / 7 ≤ x * Real.log (1 + 1 / (2 * x)) := by
          have hm := mul_le_mul_of_nonneg_left hrat hx0.le
          have halg1 : x * (2 * (1 / (2 * x)) / (2 + 1 / (2 * x))) = 2 * x / (4 * x + 1) := by
            field_simp [hx0.ne', (by positivity : (4 * x + 1) ≠ 0)]
            ring
          have halg2 : 3 / 7 ≤ 2 * x / (4 * x + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          linarith
        have hpi_gt : Real.exp (8 / 7 : ℝ) < Real.pi := by
          have he : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have he8 : Real.exp (8 / 7 : ℝ) ^ 7 = Real.exp 8 := by
            rw [← Real.exp_nat_mul]
            congr 1
            norm_num
          have hpi4 : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
          have hpow8 : Real.exp 8 < Real.pi ^ 7 := by
            have he8_pow : Real.exp 8 = Real.exp 1 ^ 8 := by
              rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            have h1 : Real.exp 1 ^ 8 < (2719 / 1000 : ℝ) ^ 8 :=
              pow_lt_pow_left₀ he (exp_pos 1).le (by norm_num)
            have h2 : (31415 / 10000 : ℝ) ^ 7 < Real.pi ^ 7 :=
              pow_lt_pow_left₀ hpi4 (by norm_num) (by norm_num : 7 ≠ 0)
            norm_num at h1 h2
            linarith
          by_contra hle
          push Not at hle
          have : Real.pi ^ 7 ≤ Real.exp (8 / 7 : ℝ) ^ 7 :=
            pow_le_pow_left₀ pi_pos.le hle 7
          linarith
        have hlog_pi : 8 / 7 ≤ Real.log Real.pi := by
          rw [← Real.log_exp (8 / 7 : ℝ)]
          exact (Real.log_lt_log (exp_pos _) hpi_gt).le
        have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
          Real.log_mul two_ne_zero pi_ne_zero
        rw [hbinet, hlog_split]
        linarith
  have hlog_goal : Real.log (Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x) ≤
      Real.log (Real.Gamma (x + 1 / 2)) := by
    rw [htarget]
    linarith
  have hexp := exp_le_exp.mpr hlog_goal
  rwa [exp_log (mul_pos (sqrt_pos.mpr (by positivity)) (rpow_pos_of_pos (by positivity) _)),
    exp_log (Gamma_pos_of_pos hxh)] at hexp

/-- **Batir's two-sided Gamma inequality** (`x ≥ 1/2`):
`√(2 e) (x / e)^x ≤ Γ(x + 1/2) ≤ √(2 π) (x / e)^x`. -/
theorem batir_gamma_bounds {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x ≤ Real.Gamma (x + 1 / 2) ∧
      Real.Gamma (x + 1 / 2) ≤ Real.sqrt (2 * Real.pi) * (x / Real.exp 1) ^ x :=
  ⟨batir_gamma_ge hx, batir_gamma_le (by linarith)⟩

/-- Ratio corollary of Batir's inequality (`h ≥ 0`, `x ≥ h + 1/2`):
`Γ(x - h + 1/2) / Γ(x + 1/2) ≤ √(π / e) (e / x)^h`. -/
theorem batir_gamma_ratio_le {x h : ℝ} (hh : 0 ≤ h) (hx : h + 1 / 2 ≤ x) :
    Real.Gamma (x - h + 1 / 2) / Real.Gamma (x + 1 / 2) ≤
      Real.sqrt (Real.pi / Real.exp 1) * (Real.exp 1 / x) ^ h := by
  have hx_ge : 1 / 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxh0 : 0 < x - h := by linarith
  have he : 0 < Real.exp 1 := exp_pos 1
  have hnum := batir_gamma_le hxh0
  have hden := batir_gamma_ge hx_ge
  have hden_pos : 0 < Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x :=
    mul_pos (sqrt_pos.mpr (by positivity)) (rpow_pos_of_pos (by positivity) _)
  have hdiv : Real.Gamma (x - h + 1 / 2) / Real.Gamma (x + 1 / 2) ≤
      (Real.sqrt (2 * Real.pi) * ((x - h) / Real.exp 1) ^ (x - h)) /
        (Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x) :=
    div_le_div₀ (by positivity) hnum hden_pos hden
  refine hdiv.trans ?_
  have hsqrt : Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.exp 1) =
      Real.sqrt (Real.pi / Real.exp 1) := by
    rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ two_ne_zero]
  have hpow1 : ((x - h) / Real.exp 1) ^ (x - h) =
      (x - h) ^ (x - h) * (Real.exp 1) ^ (-(x - h)) := by
    rw [div_eq_mul_inv, mul_rpow hxh0.le (inv_nonneg.mpr he.le), inv_rpow he.le, rpow_neg he.le]
  have hpow2 : (x / Real.exp 1) ^ x = x ^ x * (Real.exp 1) ^ (-x) := by
    rw [div_eq_mul_inv, mul_rpow hx0.le (inv_nonneg.mpr he.le), inv_rpow he.le, rpow_neg he.le]
  have hexp_ratio : (Real.exp 1) ^ (-(x - h)) / (Real.exp 1) ^ (-x) = (Real.exp 1) ^ h := by
    rw [← rpow_sub he]
    congr 1
    ring
  have hbase_le : (x - h) ^ (x - h) ≤ x ^ (x - h) :=
    rpow_le_rpow hxh0.le (by linarith) (by linarith)
  have hx_split : x ^ x = x ^ (x - h) * x ^ h := by
    rw [← rpow_add hx0]
    congr 1
    ring
  have hquot : ((x - h) / Real.exp 1) ^ (x - h) / (x / Real.exp 1) ^ x ≤ (Real.exp 1 / x) ^ h := by
    rw [hpow1, hpow2, mul_div_mul_comm, hexp_ratio, hx_split]
    have hle1 : (x - h) ^ (x - h) / (x ^ (x - h) * x ^ h) ≤ (x ^ h)⁻¹ := by
      rw [div_le_iff₀ (mul_pos (rpow_pos_of_pos hx0 _) (rpow_pos_of_pos hx0 _)),
        inv_mul_eq_div, mul_div_assoc, div_self (rpow_pos_of_pos hx0 _).ne', mul_one]
      exact hbase_le
    calc
      (x - h) ^ (x - h) / (x ^ (x - h) * x ^ h) * (Real.exp 1) ^ h ≤
          (x ^ h)⁻¹ * (Real.exp 1) ^ h :=
        mul_le_mul_of_nonneg_right hle1 (rpow_pos_of_pos he _).le
      _ = (Real.exp 1 / x) ^ h := by
        rw [← inv_rpow hx0.le, mul_comm, ← mul_rpow he.le (inv_nonneg.mpr hx0.le), ← div_eq_mul_inv]
  calc
    (Real.sqrt (2 * Real.pi) * ((x - h) / Real.exp 1) ^ (x - h)) /
        (Real.sqrt (2 * Real.exp 1) * (x / Real.exp 1) ^ x) =
      (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.exp 1)) *
        (((x - h) / Real.exp 1) ^ (x - h) / (x / Real.exp 1) ^ x) := by ring
    _ ≤ Real.sqrt (Real.pi / Real.exp 1) * (Real.exp 1 / x) ^ h := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left hquot (sqrt_nonneg _)

/-! ### Gamma ratio lower bound for Cauchy product comparison -/

private theorem log_diff_taylor_bound {x h : ℝ} (hh : 0 ≤ h) (hxh : 0 < x - h) :
    -((h ^ 2 / 2) * (1 / (x - h) + 1 / x + 1 / (2 * (x - h) ^ 2) + 1 / (2 * x ^ 2))) ≤
      2 * (x - 1 / 2) * Real.log x - (x - h - 1 / 2) * Real.log (x - h) -
        (x + h - 1 / 2) * Real.log (x + h) := by
  have hx0 : 0 < x := by linarith
  set M : ℝ := 1 / (x - h) + 1 / x + 1 / (2 * (x - h) ^ 2) + 1 / (2 * x ^ 2)
  have hM : 0 ≤ M := by positivity
  let φ : ℝ → ℝ := fun t ↦
    2 * (x - 1 / 2) * Real.log x - (x - t - 1 / 2) * Real.log (x - t) -
      (x + t - 1 / 2) * Real.log (x + t)
  let φ' : ℝ → ℝ := fun t ↦
    Real.log (x - t) - Real.log (x + t) - 1 / (2 * (x - t)) + 1 / (2 * (x + t))
  let φ'' : ℝ → ℝ := fun t ↦
    -1 / (x - t) - 1 / (x + t) - 1 / (2 * (x - t) ^ 2) - 1 / (2 * (x + t) ^ 2)
  have hd1 : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hxt1 : 0 < x - t := by linarith [ht.2]
    have hxt2 : 0 < x + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ (x - s - 1 / 2) * Real.log (x - s))
        ((-1) * Real.log (x - t) + (x - t - 1 / 2) * ((-1) / (x - t))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ x - s - 1 / 2) (-1) t := by
        simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).sub_const (1 / 2)
      have hb : HasDerivAt (fun s : ℝ ↦ Real.log (x - s)) ((-1) / (x - t)) t := by
        simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).log hxt1.ne'
      exact ha.mul hb
    have h2 : HasDerivAt (fun s : ℝ ↦ (x + s - 1 / 2) * Real.log (x + s))
        (1 * Real.log (x + t) + (x + t - 1 / 2) * (1 / (x + t))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ x + s - 1 / 2) 1 t := by
        simpa using ((hasDerivAt_const t x).add (hasDerivAt_id t)).sub_const (1 / 2)
      have hb : HasDerivAt (fun s : ℝ ↦ Real.log (x + s)) (1 / (x + t)) t := by
        simpa using ((hasDerivAt_const t x).add (hasDerivAt_id t)).log hxt2.ne'
      exact ha.mul hb
    refine (((hasDerivAt_const t _).sub h1).sub h2).congr_deriv ?_
    simp only [φ']
    field_simp [hxt1.ne', hxt2.ne']
    ring
  have hd2 : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hxt1 : 0 < x - t := by linarith [ht.2]
    have hxt2 : 0 < x + t := by linarith [ht.1]
    have ha : HasDerivAt (fun s : ℝ ↦ Real.log (x - s)) ((-1) / (x - t)) t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).log hxt1.ne'
    have hb : HasDerivAt (fun s : ℝ ↦ Real.log (x + s)) (1 / (x + t)) t := by
      simpa using ((hasDerivAt_const t x).add (hasDerivAt_id t)).log hxt2.ne'
    have hc : HasDerivAt (fun s : ℝ ↦ (2 * (x - s))⁻¹)
        (-(2 * (-1)) / (2 * (x - t)) ^ 2) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * (x - s)) (2 * (-1)) t := by
        simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul 2
      exact hd.inv (by positivity)
    have hd : HasDerivAt (fun s : ℝ ↦ (2 * (x + s))⁻¹)
        (-(2 * 1) / (2 * (x + t)) ^ 2) t := by
      have he : HasDerivAt (fun s : ℝ ↦ 2 * (x + s)) (2 * 1) t := by
        simpa using ((hasDerivAt_const t x).add (hasDerivAt_id t)).const_mul 2
      exact he.inv (by positivity)
    have hc' : HasDerivAt (fun s : ℝ ↦ 1 / (2 * (x - s)))
        (-(2 * (-1)) / (2 * (x - t)) ^ 2) t := by
      simpa only [one_div] using hc
    have hd' : HasDerivAt (fun s : ℝ ↦ 1 / (2 * (x + s)))
        (-(2 * 1) / (2 * (x + t)) ^ 2) t := by
      simpa only [one_div] using hd
    refine (((ha.sub hb).sub hc').add hd').congr_deriv ?_
    simp only [φ'']
    field_simp [hxt1.ne', hxt2.ne']
    ring
  have hφ''_ge : ∀ t ∈ Icc (0 : ℝ) h, -M ≤ φ'' t := by
    intro t ht
    have hxt1 : x - h ≤ x - t := by linarith [ht.2]
    have hxt2 : x ≤ x + t := by linarith [ht.1]
    have h1 : 1 / (x - t) ≤ 1 / (x - h) := one_div_le_one_div_of_le hxh hxt1
    have h2 : 1 / (x + t) ≤ 1 / x := one_div_le_one_div_of_le hx0 hxt2
    have h3 : 1 / (2 * (x - t) ^ 2) ≤ 1 / (2 * (x - h) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h4 : 1 / (2 * (x + t) ^ 2) ≤ 1 / (2 * x ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hM_expand : M =
        1 / (x - h) + 1 / x + 1 / (2 * (x - h) ^ 2) + 1 / (2 * x ^ 2) := rfl
    have hneg : φ'' t =
        -(1 / (x - t) + 1 / (x + t) + 1 / (2 * (x - t) ^ 2) + 1 / (2 * (x + t) ^ 2)) := by
      simp only [φ'']; ring
    linarith
  have hφ'_ge : ∀ t ∈ Icc (0 : ℝ) h, -M * t ≤ φ' t := by
    intro t ht
    have hmono1 := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t)
      (fun s hs ↦ ((hd2 s ⟨hs.1, hs.2.trans ht.2⟩).add
        ((hasDerivAt_id s).const_mul M)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hd2 s ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩).add
        ((hasDerivAt_id s).const_mul M)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' := interior_subset hs
        have hd := (hd2 s ⟨hs'.1, hs'.2.trans ht.2⟩).add ((hasDerivAt_id s).const_mul M)
        rw [hd.deriv]
        simp only [mul_one]
        linarith [hφ''_ge s ⟨hs'.1, hs'.2.trans ht.2⟩])
    have hv := hmono1 (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    simp only [Pi.add_apply, φ', id, sub_zero, add_zero, sub_self, mul_zero] at hv
    linarith
  have hmono2 := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) h)
    (fun s hs ↦ ((hd1 s hs).add
      (((hasDerivAt_pow 2 s).const_mul (M / 2)))).continuousAt.continuousWithinAt)
    (fun s hs ↦ ((hd1 s (interior_subset hs)).add
      (((hasDerivAt_pow 2 s).const_mul (M / 2)))).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' := interior_subset hs
      have hd := (hd1 s hs').add ((hasDerivAt_pow 2 s).const_mul (M / 2))
      rw [hd.deriv]
      have hds : M / 2 * ((2 : ℕ) * s ^ (2 - 1)) = M * s := by push_cast; ring
      rw [hds]
      linarith [hφ'_ge s hs'])
  have hv2 := hmono2 (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp only [Pi.add_apply, φ, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hv2
  have hMhalf : M / 2 * h ^ 2 =
      (h ^ 2 / 2) * (1 / (x - h) + 1 / x + 1 / (2 * (x - h) ^ 2) + 1 / (2 * x ^ 2)) := by
    simp only [M]
    ring
  linarith

/-- Lower bound on the Gamma ratio `d_{n,α} = Γ(α - n/2)² / (Γ(α - n) Γ(α)) ≥ 1/2`
for `α ≥ max (n + 1) (n²)` (Lemma 9.2, Eq. `\eqref{boundratiogamma}`). -/
theorem cauchy_gamma_ratio_ge_half {n : ℕ} {α : ℝ}
    (hα1 : (n : ℝ) + 1 ≤ α) (hα2 : (n : ℝ) ^ 2 ≤ α) :
    1 / 2 ≤ Real.Gamma (α - (n : ℝ) / 2) ^ 2 / (Real.Gamma (α - (n : ℝ)) * Real.Gamma α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_div, sub_zero]
    have hgam : Real.Gamma α ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [sq, div_self (mul_ne_zero hgam hgam)]
    norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h_eq | hn2
  · have hn1 : n = 1 := h_eq.symm
    subst hn1
    simp only [Nat.cast_one] at hα1 ⊢
    have hα_ge : (2 : ℝ) ≤ α := by linarith
    have hg := (gautschi_gamma_ratio (x := α - 1) (by linarith)).2
    have heq1 : (α - 1) + 1 = α := by ring
    have heq2 : (α - 1) + 1 / 2 = α - 1 / 2 := by ring
    rw [heq1, heq2] at hg
    have hgam_half_pos : 0 < Real.Gamma (α - 1 / 2) := Gamma_pos_of_pos (by linarith)
    have hgam_sub_pos : 0 < Real.Gamma (α - 1) := Gamma_pos_of_pos (by linarith)
    have hgam_pos : 0 < Real.Gamma α := Gamma_pos_of_pos (by linarith)
    have hstep : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
      have ha : α = (α - 1) + 1 := by ring
      conv_lhs => rw [ha, Gamma_add_one (by linarith : α - 1 ≠ 0)]
    have hsq : Real.Gamma α ^ 2 < Real.Gamma (α - 1 / 2) ^ 2 * α := by
      have hmul := (div_lt_iff₀ hgam_half_pos).mp hg
      have hsq' := pow_lt_pow_left₀ hmul hgam_pos.le two_ne_zero
      rw [mul_pow, sq_sqrt (by linarith), mul_comm] at hsq'
      exact hsq'
    rw [le_div_iff₀ (mul_pos hgam_sub_pos hgam_pos)]
    have h2 : (1 / 2 : ℝ) * (Real.Gamma (α - 1) * Real.Gamma α) * α ≤
        Real.Gamma α ^ 2 := by
      rw [hstep]
      have hgam_sq_nonneg : 0 ≤ Real.Gamma (α - 1) ^ 2 := sq_nonneg _
      have hpos_prod : 0 ≤ (1 / 2 : ℝ) * (α - 1) * (α - 2) * Real.Gamma (α - 1) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          hgam_sq_nonneg
      have hid : ((α - 1) * Real.Gamma (α - 1)) ^ 2 -
          (1 / 2 : ℝ) * (Real.Gamma (α - 1) * ((α - 1) * Real.Gamma (α - 1))) * α =
          (1 / 2 : ℝ) * (α - 1) * (α - 2) * Real.Gamma (α - 1) ^ 2 := by ring
      linarith
    have htrans := h2.trans hsq.le
    exact le_of_mul_le_mul_right htrans (by linarith)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · have hα_ge : (4 : ℝ) ≤ α := by
        have h4 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
        linarith
      have hgam_sub_pos : 0 < Real.Gamma (α - 2) := Gamma_pos_of_pos (by linarith)
      have hgam_mid_pos : 0 < Real.Gamma (α - 1) := Gamma_pos_of_pos (by linarith)
      have hgam_pos : 0 < Real.Gamma α := Gamma_pos_of_pos (by linarith)
      have hstep1 : Real.Gamma (α - 1) = (α - 2) * Real.Gamma (α - 2) := by
        have h : α - 1 = (α - 2) + 1 := by ring
        conv_lhs => rw [h, Gamma_add_one (by linarith : α - 2 ≠ 0)]
      have hstep2 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
        have h : α = (α - 1) + 1 := by ring
        conv_lhs => rw [h, Gamma_add_one (by linarith : α - 1 ≠ 0)]
      have hcast2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      have hcast2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast2, hcast2', le_div_iff₀ (mul_pos hgam_sub_pos hgam_pos), hstep2, hstep1]
      have hpos_prod : 0 ≤ (1 / 2 : ℝ) * (α - 3) * (α - 2) * Real.Gamma (α - 2) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _)
      have hid : ((α - 2) * Real.Gamma (α - 2)) ^ 2 -
          (1 / 2 : ℝ) * (Real.Gamma (α - 2) * ((α - 1) * ((α - 2) * Real.Gamma (α - 2)))) =
          (1 / 2 : ℝ) * (α - 3) * (α - 2) * Real.Gamma (α - 2) ^ 2 := by ring
      linarith
    · have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      set u : ℝ := α - (n : ℝ)
      set x : ℝ := α - (n : ℝ) / 2
      set h : ℝ := (n : ℝ) / 2
      have hquad : (n : ℝ) ^ 2 ≤ 2 * u := by
        dsimp only [u]
        nlinarith
      have hu_ge4 : (4 : ℝ) ≤ u := by nlinarith
      have hxu : u ≤ x := by dsimp only [x, u]; linarith
      have hu0 : 0 < u := by linarith
      have hx0 : 0 < x := by linarith
      have hα0 : 0 < α := by linarith
      have hxh : x - h = u := by dsimp only [x, h, u]; ring
      have hxph : x + h = α := by dsimp only [x, h]; ring
      have hbin_u := Real.log_Gamma_eq_binetMu hu0
      have hbin_x := Real.log_Gamma_eq_binetMu hx0
      have hbin_a := Real.log_Gamma_eq_binetMu hα0
      have hmu_x := Real.binetMu_pos hx0
      have hmu_u := Real.binetMu_lt_inv_twelve_mul hu0
      have hmu_a := Real.binetMu_lt_inv_twelve_mul hα0
      have h12a : 1 / (12 * α) ≤ 1 / (12 * u) :=
        one_div_le_one_div_of_le (by positivity) (by dsimp only [u]; linarith)
      have htay := log_diff_taylor_bound (x := x) (h := h) (by dsimp only [h]; positivity)
        (by rw [hxh]; exact hu0)
      rw [hxh, hxph] at htay
      have hbound_quad :
          (h ^ 2 / 2) * (1 / u + 1 / x + 1 / (2 * u ^ 2) + 1 / (2 * x ^ 2)) ≤ 7 / 12 := by
        have hhsq : h ^ 2 / 2 = (n : ℝ) ^ 2 / 8 := by dsimp only [h]; ring
        rw [hhsq]
        have h1 : 1 / (2 * u ^ 2) ≤ 1 / (8 * u) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2 : 1 / x ≤ 1 / u :=
          one_div_le_one_div_of_le hu0 hxu
        have h3 : 1 / (2 * x ^ 2) ≤ 1 / (8 * u) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have hsum_le : 1 / u + 1 / x + 1 / (2 * u ^ 2) + 1 / (2 * x ^ 2) ≤ 9 / (4 * u) := by
          have hid : 1 / u + 1 / u + 1 / (8 * u) + 1 / (8 * u) = 9 / (4 * u) := by
            field_simp [hu0.ne']; ring
          linarith
        have h3' : (n : ℝ) ^ 2 / u ≤ 2 := (div_le_iff₀ hu0).mpr hquad
        have hprod : (n : ℝ) ^ 2 / 8 * (1 / u + 1 / x + 1 / (2 * u ^ 2) + 1 / (2 * x ^ 2)) ≤
            (n : ℝ) ^ 2 / 8 * (9 / (4 * u)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have hrew2 : (n : ℝ) ^ 2 / 8 * (9 / (4 * u)) = ((n : ℝ) ^ 2 / u) * (9 / 32) := by
          field_simp [hu0.ne']; ring
        linarith
      have hlog_d : -(2 / 3 : ℝ) ≤
          Real.log (Real.Gamma x ^ 2 / (Real.Gamma u * Real.Gamma α)) := by
        rw [Real.log_div (pow_ne_zero 2 (Gamma_pos_of_pos hx0).ne')
          (mul_ne_zero (Gamma_pos_of_pos hu0).ne' (Gamma_pos_of_pos hα0).ne'),
          Real.log_pow, Real.log_mul (Gamma_pos_of_pos hu0).ne' (Gamma_pos_of_pos hα0).ne',
          hbin_x, hbin_u, hbin_a]
        push_cast
        have h12u : (1 : ℝ) / (12 * u) ≤ 1 / 24 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hmu_u_le : Real.binetMu u ≤ 1 / 24 := hmu_u.le.trans h12u
        have hmu_a_le : Real.binetMu α ≤ 1 / 24 := hmu_a.le.trans (h12a.trans h12u)
        have hsplit_log :
            2 * ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 + Real.binetMu x) -
              ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + Real.binetMu u +
                ((α - 1 / 2) * Real.log α - α + Real.log (2 * Real.pi) / 2 + Real.binetMu α)) =
            (2 * (x - 1 / 2) * Real.log x - (u - 1 / 2) * Real.log u - (α - 1 / 2) * Real.log α) +
              (2 * Real.binetMu x - Real.binetMu u - Real.binetMu α) := by
          dsimp only [x, u]
          ring
        rw [hsplit_log]
        linarith
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ)) := by
        have he3 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he_pow : Real.exp 2 < 8 := by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [h2]
          nlinarith [exp_pos 1]
        have hpow3 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
        have hle2 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
          by_contra hgt
          push Not at hgt
          have : (2 : ℝ) ^ 3 < Real.exp (2 / 3 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hgt zero_le_two (by norm_num)
          linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (exp_pos _) hle2
      have hexp := exp_le_exp.mpr hlog_d
      rw [exp_log (div_pos (pow_pos (Gamma_pos_of_pos hx0) 2)
        (mul_pos (Gamma_pos_of_pos hu0) (Gamma_pos_of_pos hα0)))] at hexp
      exact hexp_half.trans hexp

end Papers.arxiv_2311_03506
