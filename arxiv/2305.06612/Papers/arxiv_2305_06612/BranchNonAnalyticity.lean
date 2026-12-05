module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2305_06612.DesingularizedSpectral
public import Papers.arxiv_2305_06612.HydrodynamicBranches

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Branch Non-Analyticity at $k = 0$ and Limiting Root Multiplicities

This module formalizes the Subsection 4.5 counterexamples under standard
Lean axioms: the small-$k$ eigenvalue branches of `sigmaShearPos` (including `primaryShearW r` for
$r \neq 1$) are $C^\infty$ rather than real-analytic at $t = 0$, and at $k = 0$ with $r < 1$
($\tau > 0$) the $\kappa \to 0$ limiting shear factor has simple zeros at $0$ and $(r - 1)/\tau$
while the limiting diffusive-acoustic factor has a triple zero at $0$ and a simple zero at
$(r - 1)/\tau$.

## Main declarations

- `Papers.arxiv_2305_06612.not_analyticAt_zero_primaryShearBranch`,
  `Papers.arxiv_2305_06612.not_analyticAt_zero_primaryShearW`:
  witnesses refuting real-analyticity at $k = 0$ via analytic continuation to $t < 0$ and the
  Stokes-sector Gaussian growth of `Complex.plasmaDispersionPos`.
- `Papers.arxiv_2305_06612.k_zero_factor_multiplicities_erratum`:
  exact root multiplicities at $\lambda = 0$ and $\lambda = (r - 1)/\tau$ for the $\kappa \to 0$
  limiting shear and diffusive-acoustic factors.

## Source correspondence

Formalizes Subsection 4.5 (`main.tex:887–890`) of Florian Kogelbauer and
Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*,
`arXiv:2305.06612v1`.

## Formalization Notes

- In Subsection 4.5 (`main.tex:887–890`) of `arXiv:2305.06612v1`, the source claims that each
  eigenvalue branch is analytic at $k = 0$ and that both $\tilde{\Sigma}_1$
  and $\tilde{\Sigma}_2$ have four-fold degeneracy at $k = 0$ for $r < 1$. In fact, the branches are
  $C^\infty$ (not real-analytic) at $k = 0$ (`not_analyticAt_zero_primaryShearBranch`), and at
  $k = 0$ with $r < 1$ the limiting shear factor has simple roots at $0$ and $(r - 1)/\tau$ while
  the limiting diffusive-acoustic factor has a triple root at $0$ and a simple root at
  $(r - 1)/\tau$ (`k_zero_factor_multiplicities_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Topology

private lemma eventually_Ioo_of_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → P t := by
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hP⟩ := h
  refine ⟨δ, hδ, fun t ht0 htδ ↦ hP ?_ ht0⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]

private lemma exists_complex_analytic_extension_at_zero {w : ℝ → ℂ} (hw : AnalyticAt ℝ w 0) :
    ∃ (δ : ℝ) (W : ℂ → ℂ), 0 < δ ∧ AnalyticOnNhd ℂ W (Metric.ball 0 δ) ∧
      ∀ x : ℝ, |x| < δ → W (x : ℂ) = w x := by
  obtain ⟨p, ρ, hp⟩ := hw
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ (1 : ℝ))
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hnorm_le : ∀ n : ℕ, ‖q n‖ ≤ ‖p n‖ := fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ)) |>.trans_eq (by simp)
  have hrad_le : ρ ≤ q.radius := by
    refine hp.r_le.trans ?_
    rw [FormalMultilinearSeries.radius]
    refine iSup_le fun r ↦ iSup_le fun C ↦ iSup_le fun hC ↦ ?_
    exact q.le_radius_of_bound C fun n ↦
      (mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r.2 n)).trans (hC n)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ρ := by
    rcases eq_or_ne ρ ⊤ with rfl | hne
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ρ.toReal := ENNReal.toReal_pos hp.r_pos.ne' hne
      refine ⟨ρ.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (ρ.toReal / 2)
          < ENNReal.ofReal ρ.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = ρ := ENNReal.ofReal_toReal hne
  obtain ⟨δ, hδ, hδ_lt⟩ := hδ_ex
  have hq_fps : HasFPowerSeriesOnBall q.sum q 0 q.radius :=
    q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad_le)
  refine ⟨δ, q.sum, hδ, ?_, fun x hx ↦ ?_⟩
  · refine hq_fps.analyticOnNhd.mono fun z hz ↦ ?_
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz).trans (hδ_lt.trans_le hrad_le)
  · have hx_eb : x ∈ Metric.eball (0 : ℝ) ρ := by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hx).trans hδ_lt
    have hwx : w x = p.sum x := by simpa using hp.sum hx_eb
    rw [hwx, FormalMultilinearSeries.sum, FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    have hmul : p n (fun _ : Fin n ↦ x) = (x ^ n : ℝ) • p n (fun _ : Fin n ↦ (1 : ℝ)) := by
      rw [show (fun _ : Fin n ↦ x) = (fun _ : Fin n ↦ x • (1 : ℝ)) by ext; simp,
        (p n).map_smul_univ]
      simp
    rw [hmul, Complex.real_smul, Complex.ofReal_pow]

private lemma plasmaDispersionPos_lower_of_near_one {s : ℝ} (hs0 : 0 < s) {wval : ℂ}
    (hW1 : ‖wval - 1‖ < 1 / 4) :
    Real.sqrt (2 * Real.pi) * Real.exp (3 / (32 * s ^ 2)) - Real.sqrt (Real.pi / 2) ≤
        ‖Complex.plasmaDispersionPos (Complex.I * wval / (-(s : ℂ)))‖ ∧
      ‖Complex.I * wval / (-(s : ℂ))‖ ≤ 2 / s := by
  set ζ : ℂ := Complex.I * wval / (-(s : ℂ))
  have hre_sub : |wval.re - 1| < 1 / 4 := by
    have := Complex.abs_re_le_norm (wval - 1)
    rw [Complex.sub_re, Complex.one_re] at this; linarith
  have him_abs : |wval.im| < 1 / 4 := by
    have := Complex.abs_im_le_norm (wval - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  have hre_ge : 3 / 4 < wval.re := by linarith [(abs_lt.mp hre_sub).1]
  have hζ_eq : ζ = (-(Complex.I * wval)) / (s : ℂ) := by dsimp only [ζ]; ring
  have hζ_re : ζ.re = wval.im / s := by rw [hζ_eq, Complex.div_ofReal_re]; simp
  have hζ_im : ζ.im = -(wval.re / s) := by rw [hζ_eq, Complex.div_ofReal_im]; simp [neg_div]
  have hre_exp : 3 / (32 * s ^ 2) ≤ (-ζ ^ 2 / 2).re := by
    have hre_sq : (-ζ ^ 2 / 2).re = (ζ.im ^ 2 - ζ.re ^ 2) / 2 := by
      simp [sq, Complex.mul_re, sub_div]
    rw [hre_sq, hζ_re, hζ_im]
    have h1 : (3 / 4 / s) ^ 2 ≤ (wval.re / s) ^ 2 := by gcongr
    have h2 : (wval.im / s) ^ 2 ≤ (1 / 4 / s) ^ 2 := by
      rw [← sq_abs (wval.im / s), abs_div, abs_of_pos hs0]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right him_abs.le hs0.le) 2
    have h3 : (3 / 4 / s) ^ 2 - (1 / 4 / s) ^ 2 = 1 / (2 * s ^ 2) := by
      field_simp [hs0.ne']; ring
    have h4 : (1 / (2 * s ^ 2)) / 2 - 3 / (32 * s ^ 2) = 5 / (32 * s ^ 2) := by
      field_simp [hs0.ne']; ring
    linarith [show (0 : ℝ) < 5 / (32 * s ^ 2) by positivity]
  have hZ_neg_bd := Complex.norm_plasmaDispersionNeg_le_of_im_nonpos
    (show ζ.im ≤ 0 by rw [hζ_im]; exact neg_nonpos.mpr (div_nonneg (by linarith) hs0.le))
  have hnorm_diff : ‖Complex.plasmaDispersionPos ζ - Complex.plasmaDispersionNeg ζ‖ =
      Real.sqrt (2 * Real.pi) * Real.exp (-ζ ^ 2 / 2).re := by
    rw [Complex.plasmaDispersionPos_sub_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  have hlow : Real.sqrt (2 * Real.pi) * Real.exp (3 / (32 * s ^ 2)) - Real.sqrt (Real.pi / 2) ≤
      ‖Complex.plasmaDispersionPos ζ‖ := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_exp) (Real.sqrt_nonneg (2 * Real.pi))
    linarith [norm_sub_le (Complex.plasmaDispersionPos ζ) (Complex.plasmaDispersionNeg ζ)]
  have hζ_norm : ‖ζ‖ ≤ 2 / s := by
    rw [hζ_eq, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    exact div_le_div_of_nonneg_right
      (by linarith [norm_sub_norm_le wval 1, norm_one (α := ℂ)]) hs0.le
  exact ⟨hlow, hζ_norm⟩

private lemma sigmaShear_poly_bounds {r s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {ζ : ℂ}
    (hζ_le : ‖ζ‖ ≤ 2 / s) :
    ‖sigmaPoly0 (-(s : ℂ)) (r : ℂ) ζ‖ ≤ 50 * (1 + |r|) / s ^ 4 ∧
      ‖sigmaPoly1 (-(s : ℂ)) (r : ℂ) ζ‖ ≤ 100 * (1 + |r|) / s ^ 4 := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs5 : s ^ 5 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs6 : s ^ 6 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hns : ‖-(s : ℂ)‖ = s := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  constructor
  · rw [sigmaPoly0_def]
    have h1 : ‖(10 : ℂ) * (-(s : ℂ)) ^ 2‖ = 10 * s ^ 2 := by
      rw [norm_mul, norm_pow, hns]; norm_num
    have h2 : ‖ζ * (r : ℂ) * (Complex.I * ζ ^ 2 * (-(s : ℂ)) + ζ - Complex.I * (-(s : ℂ)))‖ ≤
        (2 / s) * |r| * ((2 / s) ^ 2 * s + (2 / s) + s) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      calc ‖Complex.I * ζ ^ 2 * (-(s : ℂ)) + ζ - Complex.I * (-(s : ℂ))‖
          ≤ ‖Complex.I * ζ ^ 2 * (-(s : ℂ))‖ + ‖ζ‖ + ‖Complex.I * (-(s : ℂ))‖ := by
            linarith [norm_sub_le (Complex.I * ζ ^ 2 * (-(s : ℂ)) + ζ) (Complex.I * (-(s : ℂ))),
              norm_add_le (Complex.I * ζ ^ 2 * (-(s : ℂ))) ζ]
        _ = ‖ζ‖ ^ 2 * s + ‖ζ‖ + s := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, hns]
        _ ≤ (2 / s) ^ 2 * s + (2 / s) + s := by gcongr
    have hbd : 10 * s ^ 2 + (2 / s) * |r| * ((2 / s) ^ 2 * s + (2 / s) + s) ≤
        50 * (1 + |r|) / s ^ 4 := by
      rw [le_div_iff₀ (pow_pos hs0 4),
        show (10 * s ^ 2 + (2 / s) * |r| * ((2 / s) ^ 2 * s + (2 / s) + s)) * s ^ 4 =
          10 * s ^ 6 + |r| * (12 * s ^ 2 + 2 * s ^ 4) by field_simp [hs0.ne']; ring]
      nlinarith [abs_nonneg r]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [sigmaPoly1_def]
    have h1 : ‖(10 : ℂ) * Complex.I * (-(s : ℂ))‖ = 10 * s := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hns]; norm_num
    have h2 : ‖(r : ℂ) * (Complex.I * ζ ^ 4 * (-(s : ℂ)) + ζ ^ 3 -
          2 * Complex.I * ζ ^ 2 * (-(s : ℂ)) - ζ + 9 * Complex.I * (-(s : ℂ)))‖ ≤
        |r| * ((2 / s) ^ 4 * s + (2 / s) ^ 3 + 2 * (2 / s) ^ 2 * s + (2 / s) + 9 * s) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      calc ‖Complex.I * ζ ^ 4 * (-(s : ℂ)) + ζ ^ 3 - 2 * Complex.I * ζ ^ 2 * (-(s : ℂ)) - ζ +
            9 * Complex.I * (-(s : ℂ))‖
          ≤ ‖Complex.I * ζ ^ 4 * (-(s : ℂ))‖ + ‖ζ ^ 3‖ + ‖2 * Complex.I * ζ ^ 2 * (-(s : ℂ))‖ +
            ‖ζ‖ + ‖9 * Complex.I * (-(s : ℂ))‖ := by
            linarith [norm_add_le (Complex.I * ζ ^ 4 * (-(s : ℂ)) + ζ ^ 3 -
                2 * Complex.I * ζ ^ 2 * (-(s : ℂ)) - ζ) (9 * Complex.I * (-(s : ℂ))),
              norm_sub_le (Complex.I * ζ ^ 4 * (-(s : ℂ)) + ζ ^ 3 -
                2 * Complex.I * ζ ^ 2 * (-(s : ℂ))) ζ,
              norm_sub_le (Complex.I * ζ ^ 4 * (-(s : ℂ)) + ζ ^ 3)
                (2 * Complex.I * ζ ^ 2 * (-(s : ℂ))),
              norm_add_le (Complex.I * ζ ^ 4 * (-(s : ℂ))) (ζ ^ 3)]
        _ = ‖ζ‖ ^ 4 * s + ‖ζ‖ ^ 3 + 2 * ‖ζ‖ ^ 2 * s + ‖ζ‖ + 9 * s := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, mul_one, hns]; norm_num
        _ ≤ (2 / s) ^ 4 * s + (2 / s) ^ 3 + 2 * (2 / s) ^ 2 * s + (2 / s) + 9 * s := by
            gcongr
    have hbd : 10 * s + |r| * ((2 / s) ^ 4 * s + (2 / s) ^ 3 + 2 * (2 / s) ^ 2 * s +
        (2 / s) + 9 * s) ≤ 100 * (1 + |r|) / s ^ 4 := by
      rw [le_div_iff₀ (pow_pos hs0 4),
        show (10 * s + |r| * ((2 / s) ^ 4 * s + (2 / s) ^ 3 + 2 * (2 / s) ^ 2 * s +
          (2 / s) + 9 * s)) * s ^ 4 =
          10 * s ^ 5 + |r| * (24 * s + 10 * s ^ 3 + 9 * s ^ 5) by field_simp [hs0.ne']; ring]
      nlinarith [abs_nonneg r]
    exact (norm_add_le _ _).trans (by linarith)

private lemma sigmaShear_neg_nonzero_of_large_Z {r s : ℝ} (hr0 : r ≠ 0) (hs0 : 0 < s)
    (hs1 : s ≤ 1) {ζ : ℂ} (hζ_le : ‖ζ‖ ≤ 2 / s)
    (hZlow : Real.sqrt (2 * Real.pi) * Real.exp (3 / (32 * s ^ 2)) - Real.sqrt (Real.pi / 2) ≤
      ‖Complex.plasmaDispersionPos ζ‖)
    (hs_leC : s ≤ 1 / (1000 * (100 * (1 + |r|) / |r| + 10))) :
    sigmaShearPos (-(s : ℂ)) (r : ℂ) ζ ≠ 0 := by
  have hrabs : 0 < |r| := abs_pos.mpr hr0
  set C : ℝ := 100 * (1 + |r|) / |r| + 10
  have hC10 : 10 ≤ C := by
    dsimp only [C]; linarith [show (0 : ℝ) ≤ 100 * (1 + |r|) / |r| by positivity]
  have hCpos : 0 < C := by linarith
  set Z : ℂ := Complex.plasmaDispersionPos ζ
  obtain ⟨hP0, hP1⟩ := sigmaShear_poly_bounds (r := r) hs0 hs1 hζ_le
  have hpi : 1 < Real.sqrt (2 * Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
  have hsqrt_le : Real.sqrt (Real.pi / 2) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hexp_ge : 9 / (65536 * s ^ 6) ≤ Real.exp (3 / (32 * s ^ 2)) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / (32 * s ^ 2) by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    have hcube : (3 / (32 * s ^ 2)) ^ 3 / 6 = 9 / (65536 * s ^ 6) := by
      field_simp [hs0.ne']; ring
    have hsq : 0 ≤ (3 / (32 * s ^ 2)) ^ 2 := sq_nonneg _
    have hlin : 0 ≤ 3 / (32 * s ^ 2) := by positivity
    linarith
  have hZ1 : 9 / (65536 * s ^ 6) - 2 ≤ ‖Z‖ := by
    have hm := mul_le_mul hpi.le hexp_ge (by positivity) (Real.sqrt_nonneg (2 * Real.pi))
    linarith [hZlow, hsqrt_le]
  have hs_small : s ≤ 1 / 10000 :=
    hs_leC.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hCs : C * s ≤ 1 / 1000 := by
    calc C * s ≤ C * (1 / (1000 * C)) := mul_le_mul_of_nonneg_left hs_leC hCpos.le
      _ = 1 / 1000 := by field_simp [hCpos.ne']
  have hCs2 : C * s ^ 2 ≤ 1 / 10000000 := by
    calc C * s ^ 2 = (C * s) * s := by ring
      _ ≤ (1 / 1000) * (1 / 10000) := mul_le_mul hCs hs_small hs0.le (by norm_num)
      _ = 1 / 10000000 := by norm_num
  have hs6 : 2 * s ^ 6 ≤ 1 / 10000000 := by
    have := pow_le_pow_left₀ hs0.le hs_small 6
    linarith [show (1 / 10000 : ℝ) ^ 6 ≤ 1 / 20000000 by norm_num]
  have hZ_big : C / s ^ 4 < ‖Z‖ := by
    have hdiv : C / s ^ 4 + 2 < 9 / (65536 * s ^ 6) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 65536 * s ^ 6),
        show (C / s ^ 4 + 2) * (65536 * s ^ 6) = 65536 * (C * s ^ 2 + 2 * s ^ 6) by
          field_simp [hs0.ne']]
      linarith
    linarith
  have hZ_ge1 : 1 ≤ ‖Z‖ := by
    have : 1 ≤ C / s ^ 4 :=
      (one_le_div (pow_pos hs0 4)).mpr (by linarith [pow_le_one₀ hs0.le hs1 (n := 4)])
    linarith
  have hdom : ‖sigmaPoly0 (-(s : ℂ)) (r : ℂ) ζ + sigmaPoly1 (-(s : ℂ)) (r : ℂ) ζ * Z‖ <
      ‖(-8 * (r : ℂ)) * Z ^ 2‖ := by
    have h1 : ‖sigmaPoly0 (-(s : ℂ)) (r : ℂ) ζ + sigmaPoly1 (-(s : ℂ)) (r : ℂ) ζ * Z‖ ≤
        50 * (1 + |r|) / s ^ 4 + 100 * (1 + |r|) / s ^ 4 * ‖Z‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
    have h2 : ‖(-8 * (r : ℂ)) * Z ^ 2‖ = 8 * |r| * ‖Z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow]; norm_num
    have h3 : 150 * (1 + |r|) / s ^ 4 < 8 * |r| * ‖Z‖ := by
      have hmul : 200 * (1 + |r|) ≤ 2 * |r| * C := by
        have hC_ge : 100 * (1 + |r|) / |r| ≤ C := by dsimp only [C]; linarith
        have := mul_le_mul_of_nonneg_left hC_ge (by positivity : (0 : ℝ) ≤ 2 * |r|)
        rwa [show 2 * |r| * (100 * (1 + |r|) / |r|) = 200 * (1 + |r|) by
          field_simp [hrabs.ne']; ring] at this
      have hdiv : 150 * (1 + |r|) / s ^ 4 ≤ 2 * |r| * (C / s ^ 4) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hs0.le 4)
      have hltZ := mul_lt_mul_of_pos_left hZ_big (by positivity : (0 : ℝ) < 8 * |r|)
      have hposC : 0 < |r| * (C / s ^ 4) := by positivity
      linarith
    have h50 : 50 * (1 + |r|) / s ^ 4 ≤ 50 * (1 + |r|) / s ^ 4 * ‖Z‖ :=
      le_mul_of_one_le_right (by positivity) hZ_ge1
    have hsum_le : 50 * (1 + |r|) / s ^ 4 + 100 * (1 + |r|) / s ^ 4 * ‖Z‖ ≤
        150 * (1 + |r|) / s ^ 4 * ‖Z‖ := by
      have hsplit : 150 * (1 + |r|) / s ^ 4 * ‖Z‖ =
          50 * (1 + |r|) / s ^ 4 * ‖Z‖ + 100 * (1 + |r|) / s ^ 4 * ‖Z‖ := by ring
      linarith
    rw [h2]; nlinarith
  intro hFz
  rw [sigmaShearPos_def, sigmaShearOf_def, sigmaPoly2_def] at hFz
  have hsum0 := (mul_eq_zero.mp hFz).resolve_left (by simp [Complex.ofReal_ne_zero.mpr hs0.ne'])
  have hcontra := norm_sub_norm_le ((-8 * (r : ℂ)) * Z ^ 2)
    (-(sigmaPoly0 (-(s : ℂ)) (r : ℂ) ζ + sigmaPoly1 (-(s : ℂ)) (r : ℂ) ζ * Z))
  have hzero : (-8 * (r : ℂ)) * Z ^ 2 +
      (sigmaPoly0 (-(s : ℂ)) (r : ℂ) ζ + sigmaPoly1 (-(s : ℂ)) (r : ℂ) ζ * Z) = 0 := by
    linear_combination hsum0
  rw [sub_neg_eq_add, norm_neg, hzero, norm_zero] at hcontra
  linarith

/-- Case-1 source erratum (`\label{expandlambda}`, `main.tex:887–890`): no branch $w : \mathbb{R}
\to \mathbb{C}$ with $w(0) = 1$ solving `sigmaShearPos t r (I * w t / t) = 0` for all sufficiently
small $t > 0$ can be real-analytic at $t = 0$. -/
theorem not_analyticAt_zero_primaryShearBranch (r : ℝ) {w : ℝ → ℂ} (hw0 : w 0 = 1)
    (hzero : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      sigmaShearPos (t : ℂ) (r : ℂ) (Complex.I * w t / (t : ℂ)) = 0) :
    ¬ AnalyticAt ℝ w 0 := by
  intro han
  obtain ⟨δ₁, W, hδ₁, hW_an, hW_eq⟩ := exists_complex_analytic_extension_at_zero han
  obtain ⟨δ₂, hδ₂, hzero_Ioo⟩ := eventually_Ioo_of_nhdsGT hzero
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hW_zero : W 0 = 1 := by simpa [hw0] using hW_eq 0 (by simpa using hδ₁)
  let H : Set ℂ := {z : ℂ | z.re < Real.log δ}
  let G : ℂ → ℂ := fun z ↦
    sigmaShearPos (Complex.exp z) (r : ℂ) (Complex.I * W (Complex.exp z) / Complex.exp z)
  have hH_pre : IsPreconnected H :=
    (show Convex ℝ H from fun x hx y hy a b ha hb hab ↦ by
      change (a • x + b • y).re < Real.log δ
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : x.re < Real.log δ := hx
      have hy' : y.re < Real.log δ := hy
      have h1 : a * x.re + b * y.re < a * Real.log δ + b * Real.log δ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      rw [← add_mul, hab, one_mul] at h1
      exact h1).isPreconnected
  have hexp_ball : ∀ z ∈ H, Complex.exp z ∈ Metric.ball (0 : ℂ) δ₁ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
    exact ((Real.exp_lt_exp.mpr hz).trans_eq (Real.exp_log hδ)).trans_le (min_le_left _ _)
  have hG_an : AnalyticOnNhd ℂ G H := fun z hz ↦ by
    have hW_z : AnalyticAt ℂ (fun u ↦ W (Complex.exp u)) z :=
      (hW_an _ (hexp_ball z hz)).comp analyticAt_id.cexp
    have hexp_z : AnalyticAt ℂ Complex.exp z := analyticAt_id.cexp
    have hζ_z : AnalyticAt ℂ (fun u ↦ Complex.I * W (Complex.exp u) / Complex.exp u) z :=
      (analyticAt_const.mul hW_z).div hexp_z (Complex.exp_ne_zero z)
    have hZ_z := (Complex.analyticOnNhd_plasmaDispersionPos _ trivial).comp hζ_z
    dsimp only [G]
    simp only [sigmaShearPos_def, sigmaShearOf_def, sigmaPoly0_def, sigmaPoly1_def, sigmaPoly2_def]
    have hden : (10 : ℂ) * Complex.exp z ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.exp_ne_zero z))
    exact (analyticAt_const.div (analyticAt_const.mul (hexp_z.pow 2)) hden).mul
      ((((analyticAt_const.mul (hexp_z.pow 2)).add
        ((hζ_z.mul analyticAt_const).mul
          ((((analyticAt_const.mul (hζ_z.pow 2)).mul hexp_z).add hζ_z).sub
            (analyticAt_const.mul hexp_z)))).add
        (((analyticAt_const.mul hexp_z).add
          (analyticAt_const.mul
            ((((((analyticAt_const.mul (hζ_z.pow 4)).mul hexp_z).add (hζ_z.pow 3)).sub
              ((analyticAt_const.mul (hζ_z.pow 2)).mul hexp_z)).sub hζ_z).add
              (analyticAt_const.mul hexp_z)))).mul hZ_z)).add
        (analyticAt_const.mul (hZ_z.pow 2)))
  have hG_real : ∀ x : ℝ, x < Real.log δ → G (x : ℂ) = 0 := fun x hx ↦ by
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hexp_lt : Real.exp x < δ := (Real.exp_lt_exp.mpr hx).trans_eq (Real.exp_log hδ)
    have hW_val : W (Complex.exp (x : ℂ)) = w (Real.exp x) := by
      rw [← Complex.ofReal_exp]
      exact hW_eq _ (by rw [abs_of_pos hexp_pos]; exact hexp_lt.trans_le (min_le_left _ _))
    dsimp only [G]
    rw [hW_val, ← Complex.ofReal_exp]
    exact hzero_Ioo _ hexp_pos (hexp_lt.trans_le (min_le_right _ _))
  set x₀ : ℝ := Real.log (δ / 2)
  have hx₀_lt : x₀ < Real.log δ := Real.log_lt_log (half_pos hδ) (half_lt_self hδ)
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV_open, hz₀V, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (x₀ : ℂ) hz₀V
    set η : ℝ := min (ε / 2) ((Real.log δ - x₀) / 2)
    have hη : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx₀_lt))
    refine ⟨((x₀ + η : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hG_real (x₀ + η) ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hη]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro heq; linarith [Complex.ofReal_injective heq]
    · linarith [min_le_right (ε / 2) ((Real.log δ - x₀) / 2)]
  have hG_zero : EqOn G 0 H :=
    hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hH_pre (by simpa [H] using hx₀_lt) hfreq
  have hF_neg : ∀ s : ℝ, 0 < s → s < δ →
      sigmaShearPos (-(s : ℂ)) (r : ℂ) (Complex.I * W (-(s : ℂ)) / (-(s : ℂ))) = 0 := by
    intro s hs0 hsδ
    set z : ℂ := (Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I
    have hzH : z ∈ H := by change z.re < Real.log δ; simpa [z] using Real.log_lt_log hs0 hsδ
    have hexp_z : Complex.exp z = -(s : ℂ) := by
      dsimp only [z]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs0, Complex.exp_pi_mul_I]; ring
    have hz0 := hG_zero hzH
    dsimp only [G, Pi.zero_apply] at hz0
    rwa [hexp_z] at hz0
  have hW_near : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖W (-(s : ℂ)) - 1‖ < 1 / 4 := by
    have hneg : Tendsto (fun s : ℝ ↦ -(s : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hc : ContinuousAt (fun s : ℝ ↦ -(s : ℂ)) 0 := by fun_prop
      simpa using hc.tendsto
    have ht : Tendsto (fun s : ℝ ↦ W (-(s : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hW_zero]
      exact ((hW_an 0 (Metric.mem_ball_self hδ₁)).continuousAt.tendsto.comp hneg).mono_left
        nhdsWithin_le_nhds
    have hnorm := (ht.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    rw [sub_self, norm_zero] at hnorm
    exact hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨δ₃, hδ₃, hW_bd⟩ := eventually_Ioo_of_nhdsGT hW_near
  by_cases hr0 : r = 0
  · set s : ℝ := min (min δ δ₃ / 2) (1 / 4)
    have hs0 : 0 < s := lt_min (half_pos (lt_min hδ hδ₃)) (by norm_num)
    have hs_lt : s < min δ δ₃ := (min_le_left _ _).trans_lt (half_lt_self (lt_min hδ hδ₃))
    have hs_le : s ≤ 1 / 4 := min_le_right _ _
    have hFz := hF_neg s hs0 (hs_lt.trans_le (min_le_left _ _))
    rw [hr0, Complex.ofReal_zero, sigmaShearPos_def, sigmaShearOf_def, sigmaPoly0_def,
      sigmaPoly1_def, sigmaPoly2_def] at hFz
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have h0 := (mul_eq_zero.mp hFz).resolve_left (by simp [hsC])
    have h3 : (-10 * Complex.I * (s : ℂ)) *
        (Complex.plasmaDispersionPos (Complex.I * W (-(s : ℂ)) / (-(s : ℂ))) +
          Complex.I * (s : ℂ)) = 0 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination h0 - 10 * (s : ℂ) ^ 2 * hI
    have hZeq : Complex.plasmaDispersionPos (Complex.I * W (-(s : ℂ)) / (-(s : ℂ))) =
        -Complex.I * (s : ℂ) := by
      have hne : -10 * Complex.I * (s : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsC
      linear_combination (mul_eq_zero.mp h3).resolve_left hne
    have hZnorm : ‖Complex.plasmaDispersionPos (Complex.I * W (-(s : ℂ)) / (-(s : ℂ)))‖ = s := by
      rw [hZeq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
    have hlow := (plasmaDispersionPos_lower_of_near_one hs0
      (hW_bd s hs0 (hs_lt.trans_le (min_le_right _ _)))).1
    have hpi : 1 < Real.sqrt (2 * Real.pi) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
    have hsqrt_le : Real.sqrt (Real.pi / 2) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
    have hx : 3 / 2 ≤ 3 / (32 * s ^ 2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * s ^ 2)).mpr (by nlinarith)
    have hexp_gt : 3 ≤ Real.exp (3 / (32 * s ^ 2)) := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      linarith [Real.exp_le_exp.mpr hx]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  · set C : ℝ := 100 * (1 + |r|) / |r| + 10
    have hCpos : 0 < C := by
      have : 0 < |r| := abs_pos.mpr hr0
      positivity
    set s : ℝ := min (min δ δ₃ / 2) (min (1 / 4) (1 / (1000 * C)))
    have hs0 : 0 < s := lt_min (half_pos (lt_min hδ hδ₃)) (lt_min (by norm_num) (by positivity))
    have hs_lt : s < min δ δ₃ := (min_le_left _ _).trans_lt (half_lt_self (lt_min hδ hδ₃))
    have hs1 : s ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
    obtain ⟨hZlow, hζ_le⟩ := plasmaDispersionPos_lower_of_near_one hs0
      (hW_bd s hs0 (hs_lt.trans_le (min_le_right _ _)))
    exact sigmaShear_neg_nonzero_of_large_Z hr0 hs0 hs1 hζ_le hZlow
      ((min_le_right _ _).trans (min_le_right _ _))
      (hF_neg s hs0 (hs_lt.trans_le (min_le_left _ _)))

/-- In particular, the $C^\infty$ primary shear branch `primaryShearW r` is not real-analytic at
$t = 0$ for any $r \neq 1$. -/
theorem not_analyticAt_zero_primaryShearW {r : ℝ} (hr : r ≠ 1) :
    ¬ AnalyticAt ℝ (primaryShearW r) 0 := by
  refine not_analyticAt_zero_primaryShearBranch r (primaryShearW_zero r) ?_
  have hre : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (primaryShearW r t).re :=
    (Complex.continuous_re.continuousAt.comp
      (contDiffAt_primaryShearW_zero hr).continuousAt).tendsto.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [nhdsWithin_le_nhds (eventually_smoothSigmaShearPos_primaryShearW hr),
    nhdsWithin_le_nhds hre, eventually_mem_nhdsWithin] with t hz hpos (ht : 0 < t)
  rw [← smoothSigmaShearPos_eq_sigmaShearPos r ht hpos]
  exact hz

/-- Case-1 source erratum (`main.tex:887`): at $k = 0$ and $r < 1$ ($\tau > 0$), the $\kappa \to 0$
limiting shear factor has a simple zero at $0$ (and, for $r \neq 0$, a distinct simple zero at
$(r - 1)/\tau$), while the limiting diffusive-acoustic factor has a triple zero at $0$ (and, for
$r \neq 0$, a distinct simple zero at $(r - 1)/\tau$) — neither factor has a four-fold root. -/
theorem k_zero_factor_multiplicities_erratum {τ r : ℝ} (hτ : 0 < τ) (hr : r < 1) :
    let P_shear : ℂ → ℂ := fun lam ↦
      ((τ : ℂ) * lam) * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 2
    let P_diffAc : ℂ → ℂ := fun lam ↦
      ((τ : ℂ) * lam) ^ 3 * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 4
    let lam₂ : ℂ := (((r - 1) / τ : ℝ) : ℂ)
    lam₂ ≠ 0 ∧
    (P_shear 0 = 0 ∧ deriv P_shear 0 = (1 - (r : ℂ)) * (τ : ℂ) ∧ deriv P_shear 0 ≠ 0) ∧
    (P_diffAc 0 = 0 ∧ deriv P_diffAc 0 = 0 ∧ deriv (deriv P_diffAc) 0 = 0 ∧
      iteratedDeriv 3 P_diffAc 0 = 6 * (1 - (r : ℂ)) * (τ : ℂ) ^ 3 ∧
      iteratedDeriv 3 P_diffAc 0 ≠ 0) ∧
    (r ≠ 0 →
      P_shear lam₂ = 0 ∧ deriv P_shear lam₂ = ((r : ℂ) - 1) * (τ : ℂ) / (r : ℂ) ^ 2 ∧
      deriv P_shear lam₂ ≠ 0 ∧
      P_diffAc lam₂ = 0 ∧ deriv P_diffAc lam₂ = ((r : ℂ) - 1) ^ 3 * (τ : ℂ) / (r : ℂ) ^ 4 ∧
      deriv P_diffAc lam₂ ≠ 0) := by
  intro P_shear P_diffAc lam₂
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr).ne'
  have hr1 : (r : ℂ) - 1 ≠ 0 := fun h ↦ h1r (by linear_combination -h)
  have hlam₂_ne : lam₂ ≠ 0 := by
    dsimp only [lam₂]; rw [Complex.ofReal_ne_zero]; exact div_ne_zero (by linarith) hτ.ne'
  have hS_deriv : ∀ lam : ℂ, (τ : ℂ) * lam + 1 ≠ 0 →
      HasDerivAt P_shear
        ((τ : ℂ) * ((τ : ℂ) * lam * (1 + (r : ℂ)) + (1 - (r : ℂ))) / ((τ : ℂ) * lam + 1) ^ 3)
        lam := fun lam hden ↦ by
    have ha : HasDerivAt (fun z : ℂ ↦ (τ : ℂ) * z) (τ : ℂ) lam := by
      simpa using (hasDerivAt_id' lam).const_mul (τ : ℂ)
    have hnum := ha.fun_mul ((ha.add_const 1).sub_const (r : ℂ))
    have hd : HasDerivAt (fun z : ℂ ↦ ((τ : ℂ) * z + 1) ^ 2)
        (2 * ((τ : ℂ) * lam + 1) * (τ : ℂ)) lam := by
      simpa using (ha.add_const 1).fun_pow 2
    refine (hnum.fun_div hd (pow_ne_zero 2 hden)).congr_deriv ?_
    field_simp [hden]; ring
  have hD_deriv : ∀ lam : ℂ, (τ : ℂ) * lam + 1 ≠ 0 →
      HasDerivAt P_diffAc
        (((τ : ℂ) * lam) ^ 2 * (τ : ℂ) *
          (((r : ℂ) + 3) * ((τ : ℂ) * lam + 1) - 4 * (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 5)
        lam := fun lam hden ↦ by
    have ha : HasDerivAt (fun z : ℂ ↦ (τ : ℂ) * z) (τ : ℂ) lam := by
      simpa using (hasDerivAt_id' lam).const_mul (τ : ℂ)
    have ha3 : HasDerivAt (fun z : ℂ ↦ ((τ : ℂ) * z) ^ 3)
        (3 * ((τ : ℂ) * lam) ^ 2 * (τ : ℂ)) lam := by simpa using ha.fun_pow 3
    have hnum := ha3.fun_mul ((ha.add_const 1).sub_const (r : ℂ))
    have hd : HasDerivAt (fun z : ℂ ↦ ((τ : ℂ) * z + 1) ^ 4)
        (4 * ((τ : ℂ) * lam + 1) ^ 3 * (τ : ℂ)) lam := by
      simpa using (ha.add_const 1).fun_pow 4
    refine (hnum.fun_div hd (pow_ne_zero 4 hden)).congr_deriv ?_
    field_simp [hden]; ring
  let q : ℂ → ℂ := fun u ↦ (τ : ℂ) ^ 3 *
    (((r : ℂ) + 3) * ((τ : ℂ) * u + 1) - 4 * (r : ℂ)) / ((τ : ℂ) * u + 1) ^ 5
  have hq0 : q 0 = 3 * (1 - (r : ℂ)) * (τ : ℂ) ^ 3 := by dsimp only [q]; ring
  have hq_cd : ContDiffAt ℂ 2 q 0 := by dsimp only [q]; fun_prop (disch := simp)
  have hD_d1' : deriv P_diffAc =ᶠ[𝓝 (0 : ℂ)] fun u : ℂ ↦ u ^ 2 * q u := by
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (τ : ℂ) * z + 1 ≠ 0 :=
      (ContinuousAt.tendsto (by fun_prop)).eventually_ne (by norm_num)
    filter_upwards [hne] with u hu
    rw [(hD_deriv u hu).deriv]; dsimp only [q]; ring
  have hD_d2' : deriv (deriv P_diffAc) =ᶠ[𝓝 (0 : ℂ)]
      fun u : ℂ ↦ 2 * u * q u + u ^ 2 * deriv q u := by
    have hq_diff : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ q u := by
      filter_upwards [hq_cd.eventually (by simp)] with u hu
      exact hu.differentiableAt (by simp)
    filter_upwards [hD_d1'.deriv, hq_diff] with u hu hqu
    rw [hu]
    simpa using ((hasDerivAt_pow 2 u).fun_mul hqu.hasDerivAt).deriv
  have hd3_0 : iteratedDeriv 3 P_diffAc 0 = 6 * (1 - (r : ℂ)) * (τ : ℂ) ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hD_d2'.deriv_eq]
    have h2u : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul 2
    have h1 := h2u.fun_mul (hq_cd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ ↦ u ^ 2 * deriv q u) 0 0 := by
      have hqd : DifferentiableAt ℂ (deriv q) 0 :=
        (hq_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).fun_mul hqd.hasDerivAt
    rw [(h1.fun_add h2).deriv, hq0]; ring
  refine ⟨hlam₂_ne, ?_, ?_, ?_⟩
  · have hd0 : deriv P_shear 0 = (1 - (r : ℂ)) * (τ : ℂ) := by
      simpa [mul_comm] using (hS_deriv 0 (by norm_num)).deriv
    exact ⟨by simp [P_shear], hd0, hd0 ▸ mul_ne_zero h1r hτC⟩
  · exact ⟨by simp [P_diffAc], by rw [hD_d1'.self_of_nhds]; simp,
      by rw [hD_d2'.self_of_nhds]; simp, hd3_0,
      hd3_0 ▸ mul_ne_zero (mul_ne_zero (by norm_num) h1r) (pow_ne_zero 3 hτC)⟩
  · intro hr0
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    have htl : (τ : ℂ) * lam₂ + 1 = (r : ℂ) := by
      dsimp only [lam₂]; push_cast; field_simp [hτC]; ring
    have htl' : (τ : ℂ) * lam₂ = (r : ℂ) - 1 := by linear_combination htl
    have hden : (τ : ℂ) * lam₂ + 1 ≠ 0 := htl ▸ hrC
    have hSd2 : deriv P_shear lam₂ = ((r : ℂ) - 1) * (τ : ℂ) / (r : ℂ) ^ 2 := by
      rw [(hS_deriv lam₂ hden).deriv, htl, htl']; field_simp [hrC]; ring
    have hDd2 : deriv P_diffAc lam₂ = ((r : ℂ) - 1) ^ 3 * (τ : ℂ) / (r : ℂ) ^ 4 := by
      rw [(hD_deriv lam₂ hden).deriv, htl, htl']; field_simp [hrC]; ring
    exact ⟨by dsimp only [P_shear]; rw [htl']; simp, hSd2,
      hSd2 ▸ div_ne_zero (mul_ne_zero hr1 hτC) (pow_ne_zero 2 hrC),
      by dsimp only [P_diffAc]; rw [htl']; simp, hDd2,
      hDd2 ▸ div_ne_zero (mul_ne_zero (pow_ne_zero 3 hr1) hτC) (pow_ne_zero 4 hrC)⟩

end Papers.arxiv_2305_06612

end
