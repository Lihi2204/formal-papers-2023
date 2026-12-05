module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Cut-Plane Analytic Continuation of `${}_2F_1(a, a + 1/2; c; z)`

Principal-branch analytic continuation of the Gauss hypergeometric function
${}_2F_1(a, a + 1/2; c; z)$ to the cut complex plane $\mathbb{C} \setminus [1, \infty)$ via
Gauss's quadratic transformation, specialized in `hypergeomHalfShift` to
${}_2F_1((n + t)/2, (n + t)/2 + 1/2; n + 1; z)$ appearing in the discrete Bessel functions of
*Discrete Bessel functions and discrete wave equation* (`arXiv:2306.14656`).

## Main declarations

* `Papers.arxiv_2306_14656.quadraticHypergeom`: principal-branch analytic continuation of
  ${}_2F_1(a, a + 1/2; c; z)$ to `{z : ℂ | 1 - z ∈ Complex.slitPlane}`.
* `Papers.arxiv_2306_14656.analyticOnNhd_quadraticHypergeom`: complex analyticity of
  `quadraticHypergeom a c` on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`.
* `Papers.arxiv_2306_14656.quadraticHypergeom_eq_ordinaryHypergeometric`: Gauss's quadratic
  transformation agreeing with `ordinaryHypergeometric a (a + 1 / 2) c z` on `‖z‖ < 1`.
* `Papers.arxiv_2306_14656.hypergeomHalfShift`,
  `Papers.arxiv_2306_14656.analyticOnNhd_hypergeomHalfShift`,
  `Papers.arxiv_2306_14656.hypergeomHalfShift_eq_ordinaryHypergeometric`: specialization to
  parameters `a = (n + t) / 2` and `c = n + 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Topology

/-- Principal branch analytic continuation of `₂F₁(a, a + 1/2; c; z)` to the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`) via Gauss's quadratic transformation. -/
def quadraticHypergeom (a c z : ℂ) : ℂ :=
  let s : ℂ := Complex.sqrt (1 - z)
  ((1 + s) / 2) ^ (-2 * a) *
    ordinaryHypergeometric (2 * a) (2 * a - c + 1) c ((1 - s) / (1 + s))

/-- Definitional expansion of `quadraticHypergeom`. -/
theorem quadraticHypergeom_def (a c z : ℂ) :
    quadraticHypergeom a c z =
      let s : ℂ := Complex.sqrt (1 - z)
      ((1 + s) / 2) ^ (-2 * a) *
        ordinaryHypergeometric (2 * a) (2 * a - c + 1) c ((1 - s) / (1 + s)) := rfl

/-- Evaluation of `quadraticHypergeom` at `z = 0`. -/
@[simp, grind =]
theorem quadraticHypergeom_zero (a c : ℂ) : quadraticHypergeom a c 0 = 1 := by
  simp [quadraticHypergeom]

private lemma one_add_sqrt_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) :
    1 + Complex.sqrt w ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr (Or.inl ?_)
  have hs : 0 < (Complex.sqrt w).re := (Complex.sqrt_re_pos_iff w).mpr hw
  simp only [add_re, one_re]
  linarith

private lemma one_add_sqrt_div_two_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) :
    (1 + Complex.sqrt w) / 2 ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr (Or.inl ?_)
  have hs : 0 < (Complex.sqrt w).re := (Complex.sqrt_re_pos_iff w).mpr hw
  simp only [div_ofNat_re, add_re, one_re]
  linarith

private lemma norm_one_sub_sqrt_div_one_add_sqrt_lt_one {w : ℂ} (hw : w ∈ slitPlane) :
    ‖(1 - Complex.sqrt w) / (1 + Complex.sqrt w)‖ < 1 := by
  have hs : 0 < (Complex.sqrt w).re := (Complex.sqrt_re_pos_iff w).mpr hw
  have h1s_ne : 1 + Complex.sqrt w ≠ 0 := slitPlane_ne_zero (one_add_sqrt_mem_slitPlane hw)
  rw [norm_div, div_lt_one (norm_pos_iff.mpr h1s_ne),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, zero_sub, zero_add]
  nlinarith

private lemma analyticAt_complex_sqrt {w : ℂ} (hw : w ∈ slitPlane) :
    AnalyticAt ℂ Complex.sqrt w := by
  have heq : Complex.sqrt = fun u : ℂ ↦ u ^ (1 / 2 : ℂ) := by
    ext u
    rw [Complex.sqrt]
    norm_num
  rw [heq]
  exact analyticAt_id.cpow analyticAt_const hw

/-- `quadraticHypergeom a c` is complex-analytic on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_quadraticHypergeom (a c : ℂ) :
    AnalyticOnNhd ℂ (quadraticHypergeom a c) {z : ℂ | 1 - z ∈ slitPlane} := by
  intro z hz
  have h1z : AnalyticAt ℂ (fun u : ℂ ↦ 1 - u) z := analyticAt_const.sub analyticAt_id
  have hsqrt : AnalyticAt ℂ (fun u : ℂ ↦ Complex.sqrt (1 - u)) z :=
    (analyticAt_complex_sqrt hz).comp h1z
  have hbase : AnalyticAt ℂ (fun u : ℂ ↦ (1 + Complex.sqrt (1 - u)) / 2) z :=
    (analyticAt_const.add hsqrt).div analyticAt_const two_ne_zero
  have hpow : AnalyticAt ℂ (fun u : ℂ ↦ ((1 + Complex.sqrt (1 - u)) / 2) ^ (-2 * a)) z :=
    hbase.cpow analyticAt_const (one_add_sqrt_div_two_mem_slitPlane hz)
  have h1s_ne : 1 + Complex.sqrt (1 - z) ≠ 0 :=
    slitPlane_ne_zero (one_add_sqrt_mem_slitPlane hz)
  have hmob : AnalyticAt ℂ
      (fun u : ℂ ↦ (1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u))) z :=
    (analyticAt_const.sub hsqrt).div (analyticAt_const.add hsqrt) h1s_ne
  have h2F1 : AnalyticAt ℂ (ordinaryHypergeometric (2 * a) (2 * a - c + 1) c)
      ((fun u : ℂ ↦ (1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u))) z) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * a - c + 1) c _
      (by
        simpa [Metric.mem_ball, dist_zero_right] using
          norm_one_sub_sqrt_div_one_add_sqrt_lt_one hz)
  exact hpow.mul
    (AnalyticAt.comp
      (f := fun u : ℂ ↦ (1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u)))
      h2F1 hmob)

private lemma hasDerivAt_complex_sqrt {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt w)) w := by
  have heq : Complex.sqrt = fun u : ℂ ↦ u ^ (1 / 2 : ℂ) := by
    ext u
    rw [Complex.sqrt]
    norm_num
  have hsqrt_w : w ^ (1 / 2 : ℂ) = Complex.sqrt w := by
    rw [Complex.sqrt]
    norm_num
  rw [heq]
  have hd := (hasDerivAt_id w).cpow_const (c := (1 / 2 : ℂ)) hw
  refine hd.congr_deriv ?_
  have hs_ne : Complex.sqrt w ≠ 0 := by
    have hpos := (Complex.sqrt_re_pos_iff w).mpr hw
    intro h0
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hp : (id w) ^ ((1 / 2 : ℂ) - 1) = (Complex.sqrt w)⁻¹ := by
    have hexp : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [id_eq, hexp, cpow_neg, hsqrt_w]
  dsimp only
  rw [hp, hsqrt_w]
  field_simp [hs_ne]

private lemma quadraticHypergeom_ode (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let g := quadraticHypergeom a c
    z * (1 - z) * deriv (deriv g) z + (c - (2 * a + 3 / 2) * z) * deriv g z -
      a * (a + 1 / 2) * g z = 0 := by
  intro g
  let F : ℂ → ℂ := fun w ↦ ordinaryHypergeometric (2 * a) (2 * a - c + 1) c w
  have hw_slit : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - u ∈ slitPlane := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact Complex.slitPlane_one_sub_of_norm_lt_one hu
  have hmob_ball : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      (1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u)) ∈ Metric.ball (0 : ℂ) 1 :=
    fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact norm_one_sub_sqrt_div_one_add_sqrt_lt_one (hw_slit u hu)
  have hd1 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g
        (let s := Complex.sqrt (1 - u)
         let w := (1 - s) / (1 + s)
         ((1 + s) / 2) ^ (-2 * a) *
           (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w)) u := by
    intro u hu
    have hslit : 1 - u ∈ slitPlane := hw_slit u hu
    have hs_pos : 0 < (Complex.sqrt (1 - u)).re := (Complex.sqrt_re_pos_iff (1 - u)).mpr hslit
    have hs_ne : Complex.sqrt (1 - u) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
    have h1s_slit : 1 + Complex.sqrt (1 - u) ∈ slitPlane := one_add_sqrt_mem_slitPlane hslit
    have h1s_ne : 1 + Complex.sqrt (1 - u) ≠ 0 := slitPlane_ne_zero h1s_slit
    have hbase_slit : (1 + Complex.sqrt (1 - u)) / 2 ∈ slitPlane :=
      one_add_sqrt_div_two_mem_slitPlane hslit
    have hbase_ne : (1 + Complex.sqrt (1 - u)) / 2 ≠ 0 := slitPlane_ne_zero hbase_slit
    have hd_s : HasDerivAt (fun v : ℂ ↦ Complex.sqrt (1 - v))
        (-(1 / (2 * Complex.sqrt (1 - u)))) u := by
      refine ((hasDerivAt_complex_sqrt hslit).comp u
        ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u))).congr_deriv ?_
      ring
    have hd_sub : HasDerivAt (fun v : ℂ ↦ 1 - Complex.sqrt (1 - v))
        (1 / (2 * Complex.sqrt (1 - u))) u := by
      convert (hasDerivAt_const u (1 : ℂ)).sub hd_s using 1
      ring
    have hd_add : HasDerivAt (fun v : ℂ ↦ 1 + Complex.sqrt (1 - v))
        (-(1 / (2 * Complex.sqrt (1 - u)))) u := by
      convert (hasDerivAt_const u (1 : ℂ)).add hd_s using 1
      ring
    have hd_base : HasDerivAt (fun v : ℂ ↦ (1 + Complex.sqrt (1 - v)) / 2)
        (-(1 / (4 * Complex.sqrt (1 - u)))) u := by
      refine (hd_add.div_const 2).congr_deriv ?_
      field_simp [hs_ne]; ring
    have hd_pow : HasDerivAt (fun v : ℂ ↦ ((1 + Complex.sqrt (1 - v)) / 2) ^ (-2 * a))
        (((1 + Complex.sqrt (1 - u)) / 2) ^ (-2 * a) *
          (a / (Complex.sqrt (1 - u) * (1 + Complex.sqrt (1 - u))))) u := by
      refine (hd_base.cpow_const (c := -2 * a) hbase_slit).congr_deriv ?_
      have hcp : ((1 + Complex.sqrt (1 - u)) / 2) ^ (-2 * a - 1) =
          ((1 + Complex.sqrt (1 - u)) / 2) ^ (-2 * a) * ((1 + Complex.sqrt (1 - u)) / 2)⁻¹ := by
        rw [sub_eq_add_neg (-2 * a) 1, cpow_add _ _ hbase_ne, cpow_neg, cpow_one]
      rw [hcp]
      field_simp [hs_ne, h1s_ne]
      ring
    have hd_mob : HasDerivAt
        (fun v : ℂ ↦ (1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v)))
        (1 / (Complex.sqrt (1 - u) * (1 + Complex.sqrt (1 - u)) ^ 2)) u := by
      refine (hd_sub.div hd_add h1s_ne).congr_deriv ?_
      field_simp [hs_ne, h1s_ne]
      ring
    have hF_diff : DifferentiableAt ℂ F
        ((1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u))) :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * a - c + 1) c _
        (hmob_ball u hu)).differentiableAt
    have hd_F : HasDerivAt
        (fun v : ℂ ↦ F ((1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v))))
        (deriv F ((1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u))) *
          (1 / (Complex.sqrt (1 - u) * (1 + Complex.sqrt (1 - u)) ^ 2))) u :=
      HasDerivAt.comp u (h₂ := F)
        (h := fun v : ℂ ↦ (1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v)))
        hF_diff.hasDerivAt hd_mob
    refine (hd_pow.mul hd_F).congr_deriv ?_
    dsimp only
    ring
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hslit : 1 - z ∈ slitPlane := hw_slit z hz_ball
  have hs_pos : 0 < (Complex.sqrt (1 - z)).re := (Complex.sqrt_re_pos_iff (1 - z)).mpr hslit
  have hs_ne : Complex.sqrt (1 - z) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_re] at hs_pos; exact lt_irrefl 0 hs_pos
  have h1s_ne : 1 + Complex.sqrt (1 - z) ≠ 0 := slitPlane_ne_zero (one_add_sqrt_mem_slitPlane hslit)
  have hbase_slit : (1 + Complex.sqrt (1 - z)) / 2 ∈ slitPlane :=
    one_add_sqrt_div_two_mem_slitPlane hslit
  have hbase_ne : (1 + Complex.sqrt (1 - z)) / 2 ≠ 0 := slitPlane_ne_zero hbase_slit
  have hev_deriv : deriv g =ᶠ[𝓝 z] fun u : ℂ ↦
      let s := Complex.sqrt (1 - u)
      let w := (1 - s) / (1 + s)
      ((1 + s) / 2) ^ (-2 * a) *
        (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with u hu
    exact (hd1 u hu).deriv
  -- Compute second derivative at `z` via `HasDerivAt` on the right-hand side of `hev_deriv`.
  let s : ℂ := Complex.sqrt (1 - z)
  let w : ℂ := (1 - s) / (1 + s)
  have hw_norm : ‖w‖ < 1 := norm_one_sub_sqrt_div_one_add_sqrt_lt_one hslit
  have hd_s : HasDerivAt (fun v : ℂ ↦ Complex.sqrt (1 - v)) (-(1 / (2 * s))) z := by
    refine ((hasDerivAt_complex_sqrt hslit).comp z
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))).congr_deriv ?_
    dsimp only [s]; ring
  have hd_sub : HasDerivAt (fun v : ℂ ↦ 1 - Complex.sqrt (1 - v)) (1 / (2 * s)) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub hd_s using 1
    ring
  have hd_add : HasDerivAt (fun v : ℂ ↦ 1 + Complex.sqrt (1 - v)) (-(1 / (2 * s))) z := by
    convert (hasDerivAt_const z (1 : ℂ)).add hd_s using 1
    ring
  have hd_base : HasDerivAt (fun v : ℂ ↦ (1 + Complex.sqrt (1 - v)) / 2)
      (-(1 / (4 * s))) z := by
    refine (hd_add.div_const 2).congr_deriv ?_
    dsimp only [s]; field_simp [hs_ne]; ring
  have hd_pow : HasDerivAt (fun v : ℂ ↦ ((1 + Complex.sqrt (1 - v)) / 2) ^ (-2 * a))
      (((1 + s) / 2) ^ (-2 * a) * (a / (s * (1 + s)))) z := by
    refine (hd_base.cpow_const (c := -2 * a) hbase_slit).congr_deriv ?_
    dsimp only [s]
    have hcp : ((1 + Complex.sqrt (1 - z)) / 2) ^ (-2 * a - 1) =
        ((1 + Complex.sqrt (1 - z)) / 2) ^ (-2 * a) * ((1 + Complex.sqrt (1 - z)) / 2)⁻¹ := by
      rw [sub_eq_add_neg (-2 * a) 1, cpow_add _ _ hbase_ne, cpow_neg, cpow_one]
    rw [hcp]; field_simp [hs_ne, h1s_ne]; ring
  have hd_mob : HasDerivAt
      (fun v : ℂ ↦ (1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v)))
      (1 / (s * (1 + s) ^ 2)) z := by
    refine (hd_sub.div hd_add h1s_ne).congr_deriv ?_
    dsimp only [s]; field_simp [hs_ne, h1s_ne]; ring
  have hF_ana : AnalyticAt ℂ F w :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * a - c + 1) c w
      (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)
  have hF'_ana : AnalyticAt ℂ (deriv F) w := hF_ana.deriv
  have hd_Fw : HasDerivAt
      (fun v : ℂ ↦ F ((1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v))))
      (deriv F w * (1 / (s * (1 + s) ^ 2))) z :=
    HasDerivAt.comp z (h₂ := F)
      (h := fun v : ℂ ↦ (1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v)))
      hF_ana.differentiableAt.hasDerivAt hd_mob
  have hd_F'w : HasDerivAt
      (fun v : ℂ ↦ deriv F ((1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v))))
      (deriv (deriv F) w * (1 / (s * (1 + s) ^ 2))) z :=
    HasDerivAt.comp z (h₂ := deriv F)
      (h := fun v : ℂ ↦ (1 - Complex.sqrt (1 - v)) / (1 + Complex.sqrt (1 - v)))
      hF'_ana.differentiableAt.hasDerivAt hd_mob
  have hd_c1 : HasDerivAt (fun v : ℂ ↦ a / (Complex.sqrt (1 - v) * (1 + Complex.sqrt (1 - v))))
      (a * (1 + 2 * s) / (2 * s ^ 3 * (1 + s) ^ 2)) z := by
    have hden : HasDerivAt (fun v : ℂ ↦ Complex.sqrt (1 - v) * (1 + Complex.sqrt (1 - v)))
        (-(1 + 2 * s) / (2 * s)) z := by
      refine (hd_s.mul hd_add).congr_deriv ?_
      dsimp only [s]; field_simp [hs_ne]; ring
    refine ((hasDerivAt_const z a).div hden (mul_ne_zero hs_ne h1s_ne)).congr_deriv ?_
    dsimp only [s]; field_simp [hs_ne, h1s_ne]; ring
  have hd_c2 : HasDerivAt (fun v : ℂ ↦ 1 / (Complex.sqrt (1 - v) * (1 + Complex.sqrt (1 - v)) ^ 2))
      ((1 + 3 * s) / (2 * s ^ 3 * (1 + s) ^ 3)) z := by
    have hden : HasDerivAt (fun v : ℂ ↦ Complex.sqrt (1 - v) * (1 + Complex.sqrt (1 - v)) ^ 2)
        (-(1 + s) * (1 + 3 * s) / (2 * s)) z := by
      have hsq_d : HasDerivAt (fun v : ℂ ↦ (1 + Complex.sqrt (1 - v)) ^ 2)
          (2 * (1 + s) * (-(1 / (2 * s)))) z := by
        convert hd_add.pow 2 using 1
        ring
      refine (hd_s.mul hsq_d).congr_deriv ?_
      dsimp only [s]; field_simp [hs_ne]; ring
    refine ((hasDerivAt_const z (1 : ℂ)).div hden
      (mul_ne_zero hs_ne (pow_ne_zero 2 h1s_ne))).congr_deriv ?_
    dsimp only [s]; field_simp [hs_ne, h1s_ne]; ring
  have hd_inner : HasDerivAt
      (fun v : ℂ ↦
        let sv := Complex.sqrt (1 - v)
        let wv := (1 - sv) / (1 + sv)
        a / (sv * (1 + sv)) * F wv + 1 / (sv * (1 + sv) ^ 2) * deriv F wv)
      ((a * (1 + 2 * s) / (2 * s ^ 3 * (1 + s) ^ 2)) * F w +
        (a / (s * (1 + s))) * (deriv F w * (1 / (s * (1 + s) ^ 2))) +
        ((1 + 3 * s) / (2 * s ^ 3 * (1 + s) ^ 3)) * deriv F w +
        (1 / (s * (1 + s) ^ 2)) * (deriv (deriv F) w * (1 / (s * (1 + s) ^ 2)))) z := by
    refine ((hd_c1.mul hd_Fw).add (hd_c2.mul hd_F'w)).congr_deriv ?_
    dsimp only [w, s]
    ring
  have hd2 : HasDerivAt (deriv g)
      (((1 + s) / 2) ^ (-2 * a) * (a / (s * (1 + s))) *
        (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) +
      ((1 + s) / 2) ^ (-2 * a) *
        ((a * (1 + 2 * s) / (2 * s ^ 3 * (1 + s) ^ 2)) * F w +
          (a / (s * (1 + s))) * (deriv F w * (1 / (s * (1 + s) ^ 2))) +
          ((1 + 3 * s) / (2 * s ^ 3 * (1 + s) ^ 3)) * deriv F w +
          (1 / (s * (1 + s) ^ 2)) * (deriv (deriv F) w * (1 / (s * (1 + s) ^ 2))))) z :=
    (hd_pow.mul hd_inner).congr_of_eventuallyEq hev_deriv
  have hg1 : deriv g z = ((1 + s) / 2) ^ (-2 * a) *
      (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) := (hd1 z hz_ball).deriv
  have hg2 : deriv (deriv g) z = _ := hd2.deriv
  -- Apply `ordinaryHypergeometric_ode` at `w` and clear denominators using `s ^ 2 = 1 - z`.
  have hF_ode := ordinaryHypergeometric_ode (2 * a) (2 * a - c + 1) hc hw_norm
  change w * (1 - w) * deriv (deriv F) w +
    (c - (2 * a + (2 * a - c + 1) + 1) * w) * deriv F w -
    2 * a * (2 * a - c + 1) * F w = 0 at hF_ode
  have hsq : s ^ 2 = 1 - z := sq_sqrt (1 - z)
  have hz_eq : z = 1 - s ^ 2 := by
    calc
      z = 1 - (1 - z) := by ring
      _ = 1 - s ^ 2 := by rw [← hsq]
  have hw_eq : w = (1 - s) / (1 + s) := rfl
  have h1w_eq : 1 - w = 2 * s / (1 + s) := by
    dsimp only [w]
    rw [one_sub_div h1s_ne]
    ring
  rw [hg2, hg1]
  dsimp only [g, quadraticHypergeom, s] at *
  -- Factor out the common prefactor `((1 + s) / 2) ^ (-2 * a)` and eliminate `deriv (deriv F) w`.
  have hmain_alg :
      z * (1 - z) *
        ((a / (s * (1 + s))) *
          (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) +
          ((a * (1 + 2 * s) / (2 * s ^ 3 * (1 + s) ^ 2)) * F w +
            (a / (s * (1 + s))) * (deriv F w * (1 / (s * (1 + s) ^ 2))) +
            ((1 + 3 * s) / (2 * s ^ 3 * (1 + s) ^ 3)) * deriv F w +
            (1 / (s * (1 + s) ^ 2)) * (deriv (deriv F) w * (1 / (s * (1 + s) ^ 2))))) +
      (c - (2 * a + 3 / 2) * z) *
        (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) -
      a * (a + 1 / 2) * F w = 0 := by
    rw [hw_eq, h1w_eq] at hF_ode
    rw [hz_eq, hw_eq]
    have hmul_ne : 2 * s ^ 3 * (1 + s) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hs_ne)) (pow_ne_zero 4 h1s_ne)
    have hcoeff :
        (1 - s ^ 2) * (1 - (1 - s ^ 2)) *
          ((a / (s * (1 + s))) *
            (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) +
            ((a * (1 + 2 * s) / (2 * s ^ 3 * (1 + s) ^ 2)) * F w +
              (a / (s * (1 + s))) * (deriv F w * (1 / (s * (1 + s) ^ 2))) +
              ((1 + 3 * s) / (2 * s ^ 3 * (1 + s) ^ 3)) * deriv F w +
              (1 / (s * (1 + s) ^ 2)) * (deriv (deriv F) w * (1 / (s * (1 + s) ^ 2))))) +
        (c - (2 * a + 3 / 2) * (1 - s ^ 2)) *
          (a / (s * (1 + s)) * F w + 1 / (s * (1 + s) ^ 2) * deriv F w) -
        a * (a + 1 / 2) * F w =
        (1 / (2 * s * (1 + s))) *
          ((1 - s) / (1 + s) * (2 * s / (1 + s)) * deriv (deriv F) w +
            (c - (2 * a + (2 * a - c + 1) + 1) * ((1 - s) / (1 + s))) * deriv F w -
            2 * a * (2 * a - c + 1) * F w) := by
      apply mul_left_cancel₀ hmul_ne
      simp only [mul_add, mul_sub, add_mul, sub_mul]
      field_simp [hs_ne, h1s_ne]
      rw [mul_div_cancel_left₀ _ (mul_ne_zero hs_ne h1s_ne)]
      dsimp only [s]
      ring
    rw [hcoeff, hF_ode, mul_zero]
  linear_combination ((1 + s) / 2) ^ (-2 * a) * hmain_alg

private lemma eq_zero_of_hypergeom_ode_analytic {h : ℂ → ℂ}
    (hana : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1))
    (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (h0 : h 0 = 0)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * (1 - z) * deriv (deriv h) z + (c - (2 * a + 3 / 2) * z) * deriv h z -
        a * (a + 1 / 2) * h z = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, h z = 0 := by
  have hderiv_zero : ∀ k : ℕ, iteratedDeriv k h 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · simpa using h0
      · -- Differentiate the ODE `k` times at `0` using `iteratedDeriv_mul`.
        have hev : (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z) =ᶠ[𝓝 (0 : ℂ)]
            fun z : ℂ ↦
              a * (a + 1 / 2) * h z - (c - (2 * a + 3 / 2) * z) * deriv h z := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
          linear_combination hode z hz
        have hiter0 : iteratedDeriv k (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z) 0 =
            iteratedDeriv k
              (fun z : ℂ ↦ a * (a + 1 / 2) * h z - (c - (2 * a + 3 / 2) * z) * deriv h z) 0 :=
          Filter.EventuallyEq.iteratedDeriv_eq k hev
        have h_hd2 : ContDiffAt ℂ ⊤ (deriv (deriv h)) 0 :=
          ((hana 0 (Metric.mem_ball_self zero_lt_one)).deriv.deriv).contDiffAt
        have h_hd1 : ContDiffAt ℂ ⊤ (deriv h) 0 :=
          ((hana 0 (Metric.mem_ball_self zero_lt_one)).deriv).contDiffAt
        have h_h : ContDiffAt ℂ ⊤ h 0 :=
          (hana 0 (Metric.mem_ball_self zero_lt_one)).contDiffAt
        have hp1 : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ z * (1 - z)) 0 := by fun_prop
        have hp2 : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ c - (2 * a + 3 / 2) * z) 0 := by fun_prop
        have hp1_deriv1 : deriv (fun z : ℂ ↦ z * (1 - z)) = fun z : ℂ ↦ 1 - 2 * z := by
          ext z
          have hd := ((hasDerivAt_id z).mul
            ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))).congr_deriv
            (show 1 * (1 - z) + z * (0 - 1) = 1 - 2 * z by ring)
          exact hd.deriv
        have hp1_deriv2 : deriv (deriv (fun z : ℂ ↦ z * (1 - z))) = fun _ : ℂ ↦ -2 := by
          rw [hp1_deriv1]
          ext z
          have hd := ((hasDerivAt_const z (1 : ℂ)).sub
            ((hasDerivAt_id z).const_mul 2)).congr_deriv (show 0 - 2 * 1 = -2 by ring)
          exact hd.deriv
        have hp1_0 : iteratedDeriv 0 (fun z : ℂ ↦ z * (1 - z)) 0 = 0 := by simp
        have hp1_1 : iteratedDeriv 1 (fun z : ℂ ↦ z * (1 - z)) 0 = 1 := by
          rw [iteratedDeriv_one, hp1_deriv1]
          norm_num
        have hp1_ge3 : ∀ i : ℕ, 3 ≤ i → iteratedDeriv i (fun z : ℂ ↦ z * (1 - z)) 0 = 0 := by
          intro i hi
          rcases i with _ | _ | _ | i
          · omega
          · omega
          · omega
          · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hp1_deriv2]
            have hd3 : deriv (fun _ : ℂ ↦ (-2 : ℂ)) = 0 := by ext _; simp
            rw [hd3]
            simp
        have hterm1 : iteratedDeriv k (fun z : ℂ ↦ z * (1 - z) * deriv (deriv h) z) 0 =
            (k : ℂ) * iteratedDeriv (k + 1) h 0 := by
          change iteratedDeriv k ((fun z : ℂ ↦ z * (1 - z)) * deriv (deriv h)) 0 = _
          rw [iteratedDeriv_mul (hp1.of_le le_top) (h_hd2.of_le le_top)]
          rcases k with _ | _ | k
          · simp [hp1_0]
          · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_zero, zero_add,
              hp1_0, hp1_1]
            simp only [Nat.choose_zero_right, Nat.cast_one, zero_mul, add_zero,
              Nat.choose_self, Nat.sub_self, mul_one, one_mul]
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
            simp
          · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
            have hrest : ∑ x ∈ range k,
                ((k + 2).choose (x + 3) : ℂ) *
                  iteratedDeriv (x + 3) (fun z : ℂ ↦ z * (1 - z)) 0 *
                  iteratedDeriv (k + 2 - (x + 3)) (deriv (deriv h)) 0 = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by
                rw [hp1_ge3 (x + 3) (by omega), mul_zero, zero_mul]
            have hshift2 : iteratedDeriv (k + 2 - 2) (deriv (deriv h)) 0 =
                iteratedDeriv (k + 2) h 0 := by
              simp only [Nat.add_sub_cancel]
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
            have hshift1 : iteratedDeriv (k + 2 - 1) (deriv (deriv h)) 0 =
                iteratedDeriv (k + 3) h 0 := by
              have hk1 : k + 2 - 1 = k + 1 := by omega
              rw [hk1, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
            rw [hrest, zero_add, hp1_0, hp1_1, hshift2, hshift1, ih (k + 2) (by omega)]
            simp only [Nat.choose_zero_right, Nat.cast_one, zero_mul, add_zero, mul_one, one_mul]
            rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_one_right]
            push_cast
            ring
        have hterm2 : iteratedDeriv k
            (fun z : ℂ ↦ a * (a + 1 / 2) * h z - (c - (2 * a + 3 / 2) * z) * deriv h z) 0 =
            -(c * iteratedDeriv (k + 1) h 0) := by
          have hsmul_cd : ContDiffAt ℂ ⊤ ((a * (a + 1 / 2)) • h) 0 :=
            h_h.const_smul (a * (a + 1 / 2))
          have hmul_cd : ContDiffAt ℂ ⊤
              ((fun x : ℂ ↦ c - (2 * a + 3 / 2) * x) * deriv h) 0 :=
            hp2.mul h_hd1
          have hsub_eq :
              iteratedDeriv k
                (((a * (a + 1 / 2)) • h) -
                  (fun x : ℂ ↦ c - (2 * a + 3 / 2) * x) * deriv h) 0 =
              iteratedDeriv k ((a * (a + 1 / 2)) • h) 0 -
                iteratedDeriv k ((fun x : ℂ ↦ c - (2 * a + 3 / 2) * x) * deriv h) 0 :=
            iteratedDeriv_sub (hsmul_cd.of_le le_top) (hmul_cd.of_le le_top)
          change iteratedDeriv k
            (((a * (a + 1 / 2)) • h) -
              (fun x : ℂ ↦ c - (2 * a + 3 / 2) * x) * deriv h) 0 = _
          rw [hsub_eq, iteratedDeriv_const_smul (h_h.of_le le_top),
            ih k (by omega), smul_zero, zero_sub]
          change -(iteratedDeriv k ((fun z : ℂ ↦ c - (2 * a + 3 / 2) * z) * deriv h) 0) = _
          rw [iteratedDeriv_mul (hp2.of_le le_top) (h_hd1.of_le le_top)]
          have hp2_0 : iteratedDeriv 0 (fun z : ℂ ↦ c - (2 * a + 3 / 2) * z) 0 = c := by simp
          rw [Finset.sum_range_succ']
          have hrest : ∑ x ∈ range k,
              (k.choose (x + 1) : ℂ) *
                iteratedDeriv (x + 1) (fun z : ℂ ↦ c - (2 * a + 3 / 2) * z) 0 *
                iteratedDeriv (k - (x + 1)) (deriv h) 0 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxlt : x < k := mem_range.mp hx
              have hshift : iteratedDeriv (k - (x + 1)) (deriv h) 0 =
                  iteratedDeriv (k - (x + 1) + 1) h 0 := by
                rw [← iteratedDeriv_succ']
              rw [hshift, ih (k - (x + 1) + 1) (by omega), mul_zero]
          rw [hrest, zero_add, hp2_0]
          simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
          rw [← iteratedDeriv_succ']
        rw [hterm1, hterm2] at hiter0
        have hfac : (c + (k : ℂ)) * iteratedDeriv (k + 1) h 0 = 0 := by
          linear_combination hiter0
        exact (mul_eq_zero.mp hfac).resolve_left (hc k)
  intro z hz
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), h w = 0 := by
    obtain ⟨r, hr⟩ := (hana 0 (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
    have hball_zero : ∀ w ∈ Metric.eball (0 : ℂ) r, h w = 0 := by
      intro w hw
      have hsum := hr.hasSum hw
      simp only [zero_add, hderiv_zero, zero_div] at hsum
      have h0_series : FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ ↦ (0 : ℂ)) = 0 := by
        ext n
        simp [FormalMultilinearSeries.ofScalars]
      rw [h0_series] at hsum
      simpa using hsum.tsum_eq.symm
    have hnhds : h =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with w hw
      exact hball_zero w hw
    exact (hnhds.filter_mono nhdsWithin_le_nhds).frequently
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq hz

/-- **Gauss quadratic transformation** on the open unit disk `‖z‖ < 1`: assuming
`∀ n : ℕ, c + n ≠ 0`,
`quadraticHypergeom a c z = ordinaryHypergeometric a (a + 1 / 2) c z`. -/
theorem quadraticHypergeom_eq_ordinaryHypergeometric (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    quadraticHypergeom a c z = ordinaryHypergeometric a (a + 1 / 2) c z := by
  let h : ℂ → ℂ := fun u ↦ quadraticHypergeom a c u - ordinaryHypergeometric a (a + 1 / 2) c u
  have hana : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1) := by
    refine (analyticOnNhd_quadraticHypergeom a c).mono ?_ |>.sub
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (a + 1 / 2) c)
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact Complex.slitPlane_one_sub_of_norm_lt_one hu
  have h0 : h 0 = 0 := by simp [h]
  have hode : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      u * (1 - u) * deriv (deriv h) u + (c - (2 * a + 3 / 2) * u) * deriv h u -
        a * (a + 1 / 2) * h u = 0 := by
    intro u hu
    have hu_norm : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hg_ode := quadraticHypergeom_ode a hc hu_norm
    have hf_ode := ordinaryHypergeometric_ode a (a + 1 / 2) hc hu_norm
    have ha_sum : a + (a + 1 / 2) + 1 = 2 * a + 3 / 2 := by ring
    rw [ha_sum] at hf_ode
    have hd1_sub : deriv h u =
        deriv (quadraticHypergeom a c) u - deriv (ordinaryHypergeometric a (a + 1 / 2) c) u :=
      deriv_sub ((analyticOnNhd_quadraticHypergeom a c u
        (Complex.slitPlane_one_sub_of_norm_lt_one hu_norm)).differentiableAt)
        ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (a + 1 / 2) c u hu).differentiableAt)
    have hd2_sub : deriv (deriv h) u =
        deriv (deriv (quadraticHypergeom a c)) u -
          deriv (deriv (ordinaryHypergeometric a (a + 1 / 2) c)) u := by
      have hev : deriv h =ᶠ[𝓝 u] fun v ↦
          deriv (quadraticHypergeom a c) v - deriv (ordinaryHypergeometric a (a + 1 / 2) c) v := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
        have hv_norm : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
        exact deriv_sub ((analyticOnNhd_quadraticHypergeom a c v
          (Complex.slitPlane_one_sub_of_norm_lt_one hv_norm)).differentiableAt)
          ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (a + 1 / 2) c v hv).differentiableAt)
      rw [hev.deriv_eq]
      exact deriv_sub
        (((analyticOnNhd_quadraticHypergeom a c u
          (Complex.slitPlane_one_sub_of_norm_lt_one hu_norm)).deriv).differentiableAt)
        (((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (a + 1 / 2) c u
          hu).deriv).differentiableAt)
    rw [hd2_sub, hd1_sub]
    dsimp only [h]
    linear_combination hg_ode - hf_ode
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  exact sub_eq_zero.mp (eq_zero_of_hypergeom_ode_analytic hana a hc h0 hode z hz_ball)

/-- Cut-plane analytic continuation `hypergeomHalfShift n t z` of
`₂F₁((n + t) / 2, (n + t) / 2 + 1 / 2; n + 1; z)` to `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
def hypergeomHalfShift (n : ℕ) (t : ℤ) (z : ℂ) : ℂ :=
  quadraticHypergeom (((n : ℂ) + (t : ℂ)) / 2) ((n : ℂ) + 1) z

/-- Definitional expansion of `hypergeomHalfShift`. -/
theorem hypergeomHalfShift_def (n : ℕ) (t : ℤ) (z : ℂ) :
    hypergeomHalfShift n t z =
      quadraticHypergeom (((n : ℂ) + (t : ℂ)) / 2) ((n : ℂ) + 1) z := rfl

/-- Evaluation of `hypergeomHalfShift` at `z = 0`. -/
@[simp, grind =]
theorem hypergeomHalfShift_zero (n : ℕ) (t : ℤ) : hypergeomHalfShift n t 0 = 1 :=
  quadraticHypergeom_zero _ _

/-- `hypergeomHalfShift n t` is complex-analytic on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_hypergeomHalfShift (n : ℕ) (t : ℤ) :
    AnalyticOnNhd ℂ (hypergeomHalfShift n t) {z : ℂ | 1 - z ∈ slitPlane} :=
  analyticOnNhd_quadraticHypergeom _ _

/-- On the open unit disk `‖z‖ < 1`, `hypergeomHalfShift n t z` agrees with
`ordinaryHypergeometric ((n + t) / 2) ((n + t) / 2 + 1 / 2) (n + 1) z`. -/
theorem hypergeomHalfShift_eq_ordinaryHypergeometric (n : ℕ) (t : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    hypergeomHalfShift n t z =
      ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2) (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2)
        ((n : ℂ) + 1) z := by
  refine quadraticHypergeom_eq_ordinaryHypergeometric _ (fun k ↦ ?_) hz
  have hpos : (0 : ℝ) < (n : ℝ) + 1 + (k : ℝ) := by positivity
  intro h0
  have hre : (((n : ℂ) + 1 + (k : ℂ))).re = (0 : ℂ).re := congrArg Complex.re h0
  simp only [add_re, natCast_re, one_re, zero_re] at hre
  linarith

end Papers.arxiv_2306_14656
