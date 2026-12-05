module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.CauchyIntegral
public import Papers.arxiv_2303_13693.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Square-Root Branch-Cut Solution (Section 2.3, Example 2)

This module formalizes the second closed-form exact solution example of Section 2.3 in Martin
Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. `exactCauchy1`: $w_1(z) = (z - a)\left(\frac{z - b}{z - a}\right)^{1/2} - z + \frac{a + b}{2}$,
   holomorphic on $\mathbb{C} \setminus [a, b]$ (`differentiableOn_exactCauchy1`) and decaying as
   $O(|z|^{-1})$ at infinity (`isBigO_exactCauchy1_inv`).
2. `exactCauchy1Plus`, `exactCauchy1Minus`: upper and lower boundary limits $w_{1,\pm}(x) =
   \lim_{\varepsilon \to 0^+} w_1(x \pm i\varepsilon)$ on $(a, b)$
   (`tendsto_exactCauchy1_plus`, `tendsto_exactCauchy1_minus`), with jump relations
   `exactCauchy1_jump_sub` ($w_{1,+} - w_{1,-} = u_1$) and `exactCauchy1_jump_add`
   ($w_{1,+} + w_{1,-} = -2x + a + b$).
3. `exactSol1`, `exactRhs1`, `finiteHilbertApply_exactSol1`, `exactSol1_satisfies_sie`:
   direct verification that $A_\Omega u_1(x) = -2x + a + b$ and $(\lambda I - A_\Omega) u_1 = f_1$
   pointwise on $(a, b)$ for $u_1(x) = 2i\sqrt{(x - a)(b - x)}$.

## Main declarations

- `Papers.arxiv_2303_13693.exactCauchy1`, `Papers.arxiv_2303_13693.exactCauchy1_def`,
  `Papers.arxiv_2303_13693.differentiableOn_exactCauchy1`,
  `Papers.arxiv_2303_13693.isBigO_exactCauchy1_inv`.
- `Papers.arxiv_2303_13693.exactCauchy1Plus`, `Papers.arxiv_2303_13693.exactCauchy1Plus_def`,
  `Papers.arxiv_2303_13693.exactCauchy1Minus`,
  `Papers.arxiv_2303_13693.exactCauchy1Minus_def`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy1_plus`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy1_minus`.
- `Papers.arxiv_2303_13693.exactSol1`, `Papers.arxiv_2303_13693.exactSol1_def`,
  `Papers.arxiv_2303_13693.exactRhs1`, `Papers.arxiv_2303_13693.exactRhs1_def`,
  `Papers.arxiv_2303_13693.exactCauchy1_jump_sub`,
  `Papers.arxiv_2303_13693.exactCauchy1_jump_add`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_exactSol1`,
  `Papers.arxiv_2303_13693.exactSol1_satisfies_sie`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.3: Example 2 (`w_1, u_1, f_1`).

## Formalization Notes

- In `Conv1D-v2.tex` line 270, $w_1$ is written with the dummy argument $w_1(x)$ and principal
  branch $\sqrt{(z - a)(z - b)}$; here we realize the branch cut on $[a, b]$ via
  $(z - a)\left(\frac{z - b}{z - a}\right)^{1/2} - z + \frac{a + b}{2}$.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology Bornology

namespace Papers.arxiv_2303_13693

/-! ### 1. Square-Root Branch-Cut Function `exactCauchy1`, Holomorphicity, and Decay -/

/-- Branch-cut analytic function $w_1(z) = (z - a)\left(\frac{z - b}{z - a}\right)^{1/2} - z +
\frac{a + b}{2}$ with branch cut along $[a, b]$ and $O(|z|^{-1})$ decay at infinity from
Section 2.3. -/
@[expose] def exactCauchy1 (a b : ℝ) (z : ℂ) : ℂ :=
  (z - a) * (((z - b) / (z - a)) ^ ((1 : ℂ) / 2)) - z + ((a + b : ℝ) : ℂ) / 2

/-- Unfolding lemma for `exactCauchy1`. -/
theorem exactCauchy1_def (a b : ℝ) (z : ℂ) :
    exactCauchy1 a b z =
      (z - a) * (((z - b) / (z - a)) ^ ((1 : ℂ) / 2)) - z + ((a + b : ℝ) : ℂ) / 2 :=
  rfl

/-- Holomorphicity of $w_1(z)$ on $\mathbb{C} \setminus [a, b]$. -/
theorem differentiableOn_exactCauchy1 {a b : ℝ} (hab : a ≤ b) :
    DifferentiableOn ℂ (exactCauchy1 a b) (Complex.ofReal '' Icc a b)ᶜ := by
  intro z hz
  have hza : z - a ≠ 0 := fun h0 ↦ hz ⟨a, left_mem_Icc.mpr hab, (sub_eq_zero.mp h0).symm⟩
  have hslit : (z - b) / (z - a) ∈ Complex.slitPlane := by
    have hm := mobius_mem_slitPlane hab hz
    have hinv : ((z - a) / (z - b))⁻¹ = (z - b) / (z - a) := inv_div _ _
    rw [← hinv, Complex.mem_slitPlane_iff]
    rw [Complex.mem_slitPlane_iff] at hm
    rcases hm with hre | him
    · left
      rw [Complex.inv_re]
      exact div_pos hre (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0, zero_re] at hre; linarith)
    · right
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.mpr him)
        (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0, zero_im] at him; exact him rfl).ne'
  have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ (w - b) / (w - a)) z :=
    ((differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hza)
  have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((w - b) / (w - a)) ^ ((1 : ℂ) / 2)) z :=
    DifferentiableAt.cpow_const hquot hslit
  have hprod : DifferentiableAt ℂ
      (fun w : ℂ ↦ (w - a) * (((w - b) / (w - a)) ^ ((1 : ℂ) / 2))) z :=
    (differentiableAt_id.sub (differentiableAt_const _)).mul hpow
  exact ((hprod.sub differentiableAt_id).add (differentiableAt_const _)).differentiableWithinAt

/-- Asymptotic decay $w_1(z) = O(|z|^{-1})$ as $|z| \to \infty$ (Section 2.3). -/
theorem isBigO_exactCauchy1_inv (a b : ℝ) :
    exactCauchy1 a b =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (|a - b| ^ 2 / 2) ?_
  filter_upwards [eventually_cobounded_le_norm (4 * (|a| + |b| + 1))] with z hz
  have hz_pos : 0 < ‖z‖ := by linarith [abs_nonneg a, abs_nonneg b]
  have hza_lower : ‖z‖ / 2 ≤ ‖z - a‖ := by
    have ha_le : (|a| : ℝ) ≤ ‖z‖ / 2 := by linarith [abs_nonneg b]
    have htri : ‖z‖ - ‖(a : ℂ)‖ ≤ ‖z - a‖ := norm_sub_norm_le z (a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hza_ne : z - a ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set w : ℂ := ((a - b : ℝ) : ℂ) / (z - a)
  have hw_norm : ‖w‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
    have hab_le : |a - b| ≤ |a| + |b| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
    have h1 : |a| + |b| ≤ 1 / 2 * (‖z‖ / 2) := by linarith
    exact hab_le.trans (h1.trans (mul_le_mul_of_nonneg_left hza_lower (by positivity)))
  have h1w_re : (1 : ℝ) / 2 ≤ (1 + w).re := by
    rw [Complex.add_re, Complex.one_re]
    have hwre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    linarith [neg_abs_le w.re]
  have h1w_ne : 1 + w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.zero_re] at this
    linarith
  have hquot : (z - b) / (z - a) = 1 + w := by
    dsimp [w]
    field_simp [hza_ne]
    push_cast
    ring
  set S : ℂ := (1 + w) ^ ((1 : ℂ) / 2)
  set T : ℂ := 1 + w / 2
  have hS_def : S = Complex.exp (Complex.log (1 + w) * ((1 : ℂ) / 2)) :=
    Complex.cpow_def_of_ne_zero h1w_ne _
  have hS_sq : S ^ 2 = 1 + w := by
    rw [hS_def, ← Complex.exp_nat_mul]
    have hexp : (2 : ℕ) * (Complex.log (1 + w) * ((1 : ℂ) / 2)) = Complex.log (1 + w) := by
      push_cast; ring
    rw [hexp, Complex.exp_log h1w_ne]
  have hS_re : (1 : ℝ) / 2 ≤ S.re := by
    rw [hS_def, Complex.exp_re]
    set e : ℂ := Complex.log (1 + w) * ((1 : ℂ) / 2)
    have he_re : e.re = Real.log ‖1 + w‖ / 2 := by
      simp only [e, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_div, mul_zero, sub_zero, Complex.log_re]
      ring
    have he_im : e.im = (1 + w).arg / 2 := by
      simp only [e, Complex.mul_im, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_div, mul_zero, zero_add, Complex.log_im]
      ring
    have harg_lt : |(1 + w).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have him_le : |e.im| ≤ Real.pi / 4 := by
      rw [he_im, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos e.im := by
      rw [← Real.cos_abs e.im, ← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him_le
    have h1w_norm_ge : (1 : ℝ) / 2 ≤ ‖1 + w‖ :=
      h1w_re.trans ((le_abs_self (1 + w).re).trans (Complex.abs_re_le_norm (1 + w)))
    have hsqrt_ge : Real.sqrt (1 / 2) ≤ Real.exp e.re := by
      rw [he_re, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
      nlinarith [Real.log_le_log (by linarith) h1w_norm_ge]
    have hprod_eq : Real.sqrt (1 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_one]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq2]
    calc (1 : ℝ) / 2
        = Real.sqrt (1 / 2) * (Real.sqrt 2 / 2) := hprod_eq.symm
      _ ≤ Real.exp e.re * Real.cos e.im :=
          mul_le_mul hsqrt_ge hcos_ge (by positivity) (Real.exp_pos _).le
  have hT_re : (3 : ℝ) / 4 ≤ T.re := by
    simp only [T, Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
    linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hST_ge : 1 ≤ ‖S + T‖ := by
    have hre : 1 ≤ (S + T).re := by rw [Complex.add_re]; linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hST_ne : S + T ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdiff_sq : (S - T) * (S + T) = -(w ^ 2 / 4) := by
    have h1 : (S - T) * (S + T) = S ^ 2 - T ^ 2 := by ring
    rw [h1, hS_sq]
    dsimp [T]
    ring
  have hST_diff : S - T = -(w ^ 2 / 4) / (S + T) := eq_div_of_mul_eq hST_ne hdiff_sq
  have hnorm_ST_diff : ‖S - T‖ ≤ ‖w‖ ^ 2 / 4 := by
    rw [hST_diff, norm_div, norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    calc ‖w‖ ^ 2 / 4 / ‖S + T‖
        ≤ (‖w‖ ^ 2 / 4) / 1 := by gcongr
      _ = ‖w‖ ^ 2 / 4 := div_one _
  have hfac : exactCauchy1 a b z = (z - a) * (S - T) := by
    rw [exactCauchy1_def, hquot]
    change (z - a) * S - z + ((a + b : ℝ) : ℂ) / 2 = (z - a) * (S - (1 + w / 2))
    have hzw : (z - a) * w = (a - b : ℝ) := by
      dsimp [w]; field_simp [hza_ne]
    calc (z - a) * S - z + ((a + b : ℝ) : ℂ) / 2
        = (z - a) * S - (z - a) - ((a - b : ℝ) : ℂ) / 2 := by push_cast; ring
      _ = (z - a) * S - (z - a) - (z - a) * w / 2 := by rw [hzw]
      _ = (z - a) * (S - (1 + w / 2)) := by ring
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), hfac, norm_mul]
  have hw_sq : ‖w‖ ^ 2 = |a - b| ^ 2 / ‖z - a‖ ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow]
  calc ‖z - a‖ * ‖S - T‖
      ≤ ‖z - a‖ * (‖w‖ ^ 2 / 4) := by gcongr
    _ = |a - b| ^ 2 / (4 * ‖z - a‖) := by
        rw [hw_sq]; field_simp [(by linarith : ‖z - a‖ ≠ 0)]
    _ ≤ |a - b| ^ 2 / (4 * (‖z‖ / 2)) := by gcongr
    _ = (|a - b| ^ 2 / 2) * ‖z‖⁻¹ := by ring

/-! ### 2. Boundary Traces and Exact Solution `exactSol1` -/

/-- Upper trace $w_{1,+}(x) = i\sqrt{(x - a)(b - x)} - x + \frac{a + b}{2}$ on $(a, b)$. -/
@[expose] def exactCauchy1Plus (a b x : ℝ) : ℂ :=
  Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2

/-- Unfolding lemma for `exactCauchy1Plus`. -/
theorem exactCauchy1Plus_def (a b x : ℝ) :
    exactCauchy1Plus a b x =
      Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2 :=
  rfl

/-- Lower trace $w_{1,-}(x) = -i\sqrt{(x - a)(b - x)} - x + \frac{a + b}{2}$ on $(a, b)$. -/
@[expose] def exactCauchy1Minus (a b x : ℝ) : ℂ :=
  -Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2

/-- Unfolding lemma for `exactCauchy1Minus`. -/
theorem exactCauchy1Minus_def (a b x : ℝ) :
    exactCauchy1Minus a b x =
      -Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2 :=
  rfl

/-- Upper boundary limit $\lim_{\varepsilon \to 0^+} w_1(x + i\varepsilon) = w_{1,+}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy1_plus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ exactCauchy1 a b ((x : ℂ) + Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy1Plus a b x)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      exactCauchy1 a b ((x : ℂ) + Complex.I * ε) =
        ((x : ℂ) + Complex.I * ε - a) *
            Complex.exp (-Complex.log (((x : ℂ) + Complex.I * ε - a) /
              ((x : ℂ) + Complex.I * ε - b)) * ((1 : ℂ) / 2)) -
          ((x : ℂ) + Complex.I * ε) + ((a + b : ℝ) : ℂ) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set z : ℂ := (x : ℂ) + Complex.I * ε
    have hz_not : z ∉ Complex.ofReal '' Icc a b := by
      rintro ⟨y, _, hy⟩
      have him := congrArg Complex.im hy
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_add, zero_mul, one_mul] at him
      linarith
    have hslit := mobius_mem_slitPlane hab.le hz_not
    obtain ⟨harg_ne, hq_ne⟩ := Complex.mem_slitPlane_iff_arg.mp hslit
    have hqinv_ne : (z - b) / (z - a) ≠ 0 := by
      rw [← inv_div]
      exact inv_ne_zero hq_ne
    have hlog_inv : Complex.log ((z - b) / (z - a)) = -Complex.log ((z - a) / (z - b)) := by
      rw [← inv_div]
      exact Complex.log_inv _ harg_ne
    rw [exactCauchy1_def, Complex.cpow_def_of_ne_zero hqinv_ne, hlog_inv]
  have hexp_lim : Tendsto (fun ε : ℝ ↦
        ((x : ℂ) + Complex.I * ε - a) *
            Complex.exp (-Complex.log (((x : ℂ) + Complex.I * ε - a) /
              ((x : ℂ) + Complex.I * ε - b)) * ((1 : ℂ) / 2)) -
          ((x : ℂ) + Complex.I * ε) + ((a + b : ℝ) : ℂ) / 2)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy1Plus a b x)) := by
    have hza_lim : Tendsto (fun ε : ℝ ↦ (x : ℂ) + Complex.I * ε - a)
        (nhdsWithin 0 (Ioi 0)) (𝓝 ((x - a : ℝ) : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (x : ℂ) + Complex.I * ε - a) 0 :=
        (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
          continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hz_lim : Tendsto (fun ε : ℝ ↦ (x : ℂ) + Complex.I * ε)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (x : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (x : ℂ) + Complex.I * ε) 0 :=
        continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_pow : Tendsto (fun ε : ℝ ↦
          Complex.exp (-Complex.log (((x : ℂ) + Complex.I * ε - a) /
            ((x : ℂ) + Complex.I * ε - b)) * ((1 : ℂ) / 2)))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (Complex.exp (-((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi) *
          ((1 : ℂ) / 2)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_mobius_log_plus hx).neg.mul tendsto_const_nhds)
    have hval : ((x - a : ℝ) : ℂ) *
          Complex.exp (-((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi) *
            ((1 : ℂ) / 2)) - (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 =
        exactCauchy1Plus a b x := by
      have harg_eq : -((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi) * ((1 : ℂ) / 2) =
          ((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) +
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hexp_val :
          Complex.exp (((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) +
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * (Real.sqrt ((b - x) / (x - a)) : ℂ) := by
        rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hrpow : Complex.exp ((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) =
            (Real.sqrt ((b - x) / (x - a)) : ℂ) := by
          rw [← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (div_pos hxa hbx),
            show (-1 / 2 : ℝ) = -(1 / 2) by ring,
            Real.rpow_neg (div_pos hxa hbx).le,
            ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
        rw [hrpow]
        push_cast
        ring
      have hsqrt_prod : ((x - a : ℝ) : ℂ) * (Real.sqrt ((b - x) / (x - a)) : ℂ) =
          (Real.sqrt ((x - a) * (b - x)) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc (x - a) * Real.sqrt ((b - x) / (x - a))
            = Real.sqrt ((x - a) ^ 2) * Real.sqrt ((b - x) / (x - a)) := by
              rw [Real.sqrt_sq hxa.le]
          _ = Real.sqrt ((x - a) ^ 2 * ((b - x) / (x - a))) :=
              (Real.sqrt_mul (sq_nonneg _) ((b - x) / (x - a))).symm
          _ = Real.sqrt ((x - a) * (b - x)) := by
              congr 1; field_simp [hxa.ne']
      rw [harg_eq, hexp_val, exactCauchy1Plus_def]
      calc ((x - a : ℝ) : ℂ) * (Complex.I * (Real.sqrt ((b - x) / (x - a)) : ℂ)) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2
          = Complex.I * (((x - a : ℝ) : ℂ) * (Real.sqrt ((b - x) / (x - a)) : ℂ)) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 := by ring
        _ = Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 := by rw [hsqrt_prod]
    rw [← hval]
    exact ((hza_lim.mul hlog_pow).sub hz_lim).add tendsto_const_nhds
  exact hexp_lim.congr' (Filter.EventuallyEq.symm hev)

/-- Lower boundary limit $\lim_{\varepsilon \to 0^+} w_1(x - i\varepsilon) = w_{1,-}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy1_minus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ exactCauchy1 a b ((x : ℂ) - Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy1Minus a b x)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      exactCauchy1 a b ((x : ℂ) - Complex.I * ε) =
        ((x : ℂ) - Complex.I * ε - a) *
            Complex.exp (-Complex.log (((x : ℂ) - Complex.I * ε - a) /
              ((x : ℂ) - Complex.I * ε - b)) * ((1 : ℂ) / 2)) -
          ((x : ℂ) - Complex.I * ε) + ((a + b : ℝ) : ℂ) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set z : ℂ := (x : ℂ) - Complex.I * ε
    have hz_not : z ∉ Complex.ofReal '' Icc a b := by
      rintro ⟨y, _, hy⟩
      have him := congrArg Complex.im hy
      simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_sub, zero_mul, one_mul] at him
      linarith
    have hslit := mobius_mem_slitPlane hab.le hz_not
    obtain ⟨harg_ne, hq_ne⟩ := Complex.mem_slitPlane_iff_arg.mp hslit
    have hqinv_ne : (z - b) / (z - a) ≠ 0 := by
      rw [← inv_div]
      exact inv_ne_zero hq_ne
    have hlog_inv : Complex.log ((z - b) / (z - a)) = -Complex.log ((z - a) / (z - b)) := by
      rw [← inv_div]
      exact Complex.log_inv _ harg_ne
    rw [exactCauchy1_def, Complex.cpow_def_of_ne_zero hqinv_ne, hlog_inv]
  have hexp_lim : Tendsto (fun ε : ℝ ↦
        ((x : ℂ) - Complex.I * ε - a) *
            Complex.exp (-Complex.log (((x : ℂ) - Complex.I * ε - a) /
              ((x : ℂ) - Complex.I * ε - b)) * ((1 : ℂ) / 2)) -
          ((x : ℂ) - Complex.I * ε) + ((a + b : ℝ) : ℂ) / 2)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy1Minus a b x)) := by
    have hza_lim : Tendsto (fun ε : ℝ ↦ (x : ℂ) - Complex.I * ε - a)
        (nhdsWithin 0 (Ioi 0)) (𝓝 ((x - a : ℝ) : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (x : ℂ) - Complex.I * ε - a) 0 :=
        (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
          continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hz_lim : Tendsto (fun ε : ℝ ↦ (x : ℂ) - Complex.I * ε)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (x : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (x : ℂ) - Complex.I * ε) 0 :=
        continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_pow : Tendsto (fun ε : ℝ ↦
          Complex.exp (-Complex.log (((x : ℂ) - Complex.I * ε - a) /
            ((x : ℂ) - Complex.I * ε - b)) * ((1 : ℂ) / 2)))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (Complex.exp (-((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi) *
          ((1 : ℂ) / 2)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_mobius_log_minus hx).neg.mul tendsto_const_nhds)
    have hval : ((x - a : ℝ) : ℂ) *
          Complex.exp (-((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi) *
            ((1 : ℂ) / 2)) - (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 =
        exactCauchy1Minus a b x := by
      have harg_eq : -((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi) * ((1 : ℂ) / 2) =
          ((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) +
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hexp_val :
          Complex.exp (((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) +
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
          -Complex.I * (Real.sqrt ((b - x) / (x - a)) : ℂ) := by
        rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
        have hrpow : Complex.exp ((-1 / 2 * Real.log ((x - a) / (b - x)) : ℝ) : ℂ) =
            (Real.sqrt ((b - x) / (x - a)) : ℂ) := by
          rw [← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (div_pos hxa hbx),
            show (-1 / 2 : ℝ) = -(1 / 2) by ring,
            Real.rpow_neg (div_pos hxa hbx).le,
            ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
        rw [hrpow]
        push_cast
        ring
      have hsqrt_prod : ((x - a : ℝ) : ℂ) * (Real.sqrt ((b - x) / (x - a)) : ℂ) =
          (Real.sqrt ((x - a) * (b - x)) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc (x - a) * Real.sqrt ((b - x) / (x - a))
            = Real.sqrt ((x - a) ^ 2) * Real.sqrt ((b - x) / (x - a)) := by
              rw [Real.sqrt_sq hxa.le]
          _ = Real.sqrt ((x - a) ^ 2 * ((b - x) / (x - a))) :=
              (Real.sqrt_mul (sq_nonneg _) ((b - x) / (x - a))).symm
          _ = Real.sqrt ((x - a) * (b - x)) := by
              congr 1; field_simp [hxa.ne']
      rw [harg_eq, hexp_val, exactCauchy1Minus_def]
      calc ((x - a : ℝ) : ℂ) * (-Complex.I * (Real.sqrt ((b - x) / (x - a)) : ℂ)) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2
          = -Complex.I * (((x - a : ℝ) : ℂ) * (Real.sqrt ((b - x) / (x - a)) : ℂ)) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 := by ring
        _ = -Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) -
            (x : ℂ) + ((a + b : ℝ) : ℂ) / 2 := by rw [hsqrt_prod]
    rw [← hval]
    exact ((hza_lim.mul hlog_pow).sub hz_lim).add tendsto_const_nhds
  exact hexp_lim.congr' (Filter.EventuallyEq.symm hev)

/-- Exact solution $u_1(x) = 2i\sqrt{(x - a)(b - x)}$ from Section 2.3. -/
@[expose] def exactSol1 (a b x : ℝ) : ℂ :=
  2 * Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ)

/-- Unfolding lemma for `exactSol1`. -/
theorem exactSol1_def (a b x : ℝ) :
    exactSol1 a b x = 2 * Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) :=
  rfl

/-- Right-hand side $f_1(x) = 2i\lambda\sqrt{(x - a)(b - x)} + 2x - a - b$ from Section 2.3. -/
@[expose] def exactRhs1 (lam : ℂ) (a b x : ℝ) : ℂ :=
  2 * Complex.I * lam * (Real.sqrt ((x - a) * (b - x)) : ℂ) + 2 * x - a - b

/-- Unfolding lemma for `exactRhs1`. -/
theorem exactRhs1_def (lam : ℂ) (a b x : ℝ) :
    exactRhs1 lam a b x =
      2 * Complex.I * lam * (Real.sqrt ((x - a) * (b - x)) : ℂ) + 2 * x - a - b :=
  rfl

/-- Jump relation $w_{1,+}(x) - w_{1,-}(x) = u_1(x)$. -/
theorem exactCauchy1_jump_sub (a b x : ℝ) :
    exactCauchy1Plus a b x - exactCauchy1Minus a b x = exactSol1 a b x := by
  simp only [exactCauchy1Plus_def, exactCauchy1Minus_def, exactSol1_def]
  ring

/-- Average trace relation $w_{1,+}(x) + w_{1,-}(x) = -2x + a + b$. -/
theorem exactCauchy1_jump_add (a b x : ℝ) :
    exactCauchy1Plus a b x + exactCauchy1Minus a b x = -2 * x + a + b := by
  simp only [exactCauchy1Plus_def, exactCauchy1Minus_def]
  push_cast
  ring

private lemma pv_inv_sub_symmetric {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ t in (-1 : ℝ)..(s - ε), 1 / (t - s)) + (∫ t in (s + ε)..(1 : ℝ), 1 / (t - s)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((1 - s) / (1 + s)))) := by
  have h1s : 0 < 1 - s := by linarith
  have hs1' : 0 < 1 + s := by linarith
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ t in (-1 : ℝ)..(s - ε), 1 / (t - s)) + (∫ t in (s + ε)..(1 : ℝ), 1 / (t - s)) =
      Real.log ((1 - s) / (1 + s)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs1' h1s)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 + s := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < 1 - s := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hL : ∫ t in (-1 : ℝ)..(s - ε), 1 / (t - s) = Real.log ε - Real.log (1 + s) := by
      have hderiv : ∀ t ∈ uIcc (-1 : ℝ) (s - ε),
          HasDerivAt (fun u : ℝ ↦ Real.log (s - u)) (1 / (t - s)) t := by
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        have hst : 0 < s - t := by linarith [ht.2]
        convert ((hasDerivAt_id' t).const_sub s).log hst.ne' using 1
        field_simp [hst.ne', (show t - s ≠ 0 by linarith [ht.2])]; ring
      have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - s)) volume (-1) (s - ε) := by
        refine (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ?_).intervalIntegrable
        rw [uIcc_of_le (by linarith)] at ht
        change t - s ≠ 0; linarith [ht.2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [sub_sub_cancel, sub_neg_eq_add, add_comm s 1]
    have hR : ∫ t in (s + ε)..(1 : ℝ), 1 / (t - s) = Real.log (1 - s) - Real.log ε := by
      have hderiv : ∀ t ∈ uIcc (s + ε) (1 : ℝ),
          HasDerivAt (fun u : ℝ ↦ Real.log (u - s)) (1 / (t - s)) t := by
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        have hts : 0 < t - s := by linarith [ht.1]
        convert ((hasDerivAt_id' t).sub_const s).log hts.ne' using 1
      have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - s)) volume (s + ε) 1 := by
        refine (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ?_).intervalIntegrable
        rw [uIcc_of_le (by linarith)] at ht
        change t - s ≠ 0; linarith [ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [add_sub_cancel_left]
    rw [hL, hR, Real.log_div h1s.ne' hs1'.ne']
    ring
  exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev)

private lemma sin_strictMonoOn_Icc :
    StrictMonoOn Real.sin (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun _ hx _ hy hxy ↦ Real.sin_lt_sin_of_lt_of_le_pi_div_two hx.1 hy.2 hxy

private lemma pv_sqrt_unit_interval {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ t in (-1 : ℝ)..(s - ε), Real.sqrt (1 - t ^ 2) / (t - s)) +
        (∫ t in (s + ε)..(1 : ℝ), Real.sqrt (1 - t ^ 2) / (t - s)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.pi * s)) := by
  have h1s : 0 < 1 - s := by linarith
  have hs1' : 0 < 1 + s := by linarith
  have hsqrt_s : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hid_within : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hreg_cont : ContinuousOn
      (fun t : ℝ ↦ if t = s then -s / Real.sqrt (1 - s ^ 2)
        else (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - s ^ 2)) / (t - s))
      (Icc (-1 : ℝ) 1) := by
    have hcont_ne : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ s →
        ContinuousWithinAt
          (fun u : ℝ ↦ if u = s then -s / Real.sqrt (1 - s ^ 2)
            else (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - s ^ 2)) / (u - s))
          (Icc (-1 : ℝ) 1) t := by
      intro t _ hts
      have hev : (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - s ^ 2)) / (u - s)) =ᶠ[𝓝 t]
          (fun u : ℝ ↦ if u = s then -s / Real.sqrt (1 - s ^ 2)
            else (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - s ^ 2)) / (u - s)) := by
        filter_upwards [eventually_ne_nhds hts] with u hus
        simp [hus]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev)
      exact ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).sub
        continuous_const).continuousAt.div
        (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr hts)
    have hderiv_s :
        HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
        convert ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)) using 1; ring
      convert h1.sqrt (by nlinarith : 1 - s ^ 2 ≠ 0) using 1
      field_simp [hsqrt_s.ne']
    have hsl : Tendsto (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - s ^ 2)) / (u - s))
        (nhdsWithin s {s}ᶜ) (𝓝 (-s / Real.sqrt (1 - s ^ 2))) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hderiv_s
      rw [tendsto_congr (fun u ↦ slope_def_field _ s u)] at h
      exact h
    have hcont_at_s : ContinuousAt
        (fun u : ℝ ↦ if u = s then -s / Real.sqrt (1 - s ^ 2)
          else (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - s ^ 2)) / (u - s)) s := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl ε hε
      refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
      by_cases hus : u = s
      · subst hus; simp [hε]
      · simpa [hus] using hball hus hu
    intro t ht
    by_cases hts : t = s
    · subst hts; exact hcont_at_s.continuousWithinAt
    · exact hcont_ne t ht hts
  set g : ℝ → ℝ := fun t ↦ if t = s then -s / Real.sqrt (1 - s ^ 2)
    else (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - s ^ 2)) / (t - s)
  have hcont_g : ContinuousOn g (Icc (-1 : ℝ) 1) := hreg_cont
  have hint_g_sub : ∀ {u v : ℝ}, -1 ≤ u → u ≤ v → v ≤ 1 → IntervalIntegrable g volume u v := by
    intro u v hu huv hv
    refine (hcont_g.mono (uIcc_subset_Icc ?_ ?_)).intervalIntegrable <;>
      simp [mem_Icc] <;> constructor <;> linarith
  have hlim_g : Tendsto (fun ε : ℝ ↦
      (∫ t in (-1 : ℝ)..(s - ε), g t) + (∫ t in (s + ε)..(1 : ℝ), g t))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t in (-1 : ℝ)..(1 : ℝ), g t)) := by
    have hcont_prim : ContinuousOn (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..x, g t) (Icc (-1 : ℝ) 1) :=
      (intervalIntegral.continuousOn_primitive (μ := volume) hcont_g.integrableOn_Icc).congr
        fun x hx ↦ intervalIntegral.integral_of_le hx.1
    have hcont_at : ContinuousAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..x, g t) s :=
      hcont_prim.continuousAt (Icc_mem_nhds hs1 hs2)
    have hL : Tendsto (fun ε : ℝ ↦ ∫ t in (-1 : ℝ)..(s - ε), g t)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t in (-1 : ℝ)..s, g t)) := by
      have hsub_t : Tendsto (fun ε : ℝ ↦ s - ε) (nhdsWithin 0 (Ioi 0)) (𝓝 s) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hid_within
      exact hcont_at.tendsto.comp hsub_t
    have hR : Tendsto (fun ε : ℝ ↦ ∫ t in (s + ε)..(1 : ℝ), g t)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ((∫ t in (-1 : ℝ)..(1 : ℝ), g t) - (∫ t in (-1 : ℝ)..s, g t))) := by
      have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (∫ t in (s + ε)..(1 : ℝ), g t) =
            (∫ t in (-1 : ℝ)..(1 : ℝ), g t) - (∫ t in (-1 : ℝ)..s + ε, g t) := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hs1' h1s)] with ε hε
        have hε0 : 0 < ε := hε.1
        have hε2 : ε < 1 - s := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hsε1 : -1 ≤ s + ε := by linarith
        have hsε2 : s + ε ≤ 1 := by linarith
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint_g_sub (le_refl _) hsε1 hsε2) (hint_g_sub hsε1 hsε2 (le_refl _))
        linarith
      have hadd_t : Tendsto (fun ε : ℝ ↦ s + ε) (nhdsWithin 0 (Ioi 0)) (𝓝 s) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hid_within
      exact (tendsto_const_nhds.sub (hcont_at.tendsto.comp hadd_t)).congr'
        (Filter.EventuallyEq.symm hev_eq)
    simpa only [add_sub_cancel] using hL.add hR
  set φ : ℝ := Real.arcsin s
  have hφ_mem : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hs1, Real.arcsin_lt_pi_div_two.mpr hs2⟩
  have hφ_Icc : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hφ_mem.1.le, hφ_mem.2.le⟩
  have hsin_φ : Real.sin φ = s := Real.sin_arcsin hs1.le hs2.le
  have hcos_φ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_mem
  have hcos_φ_eq : Real.cos φ = Real.sqrt (1 - s ^ 2) := Real.cos_arcsin s
  have hchange : ∫ t in (-1 : ℝ)..(1 : ℝ), g t =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin θ) * Real.cos θ := by
    set g_clamp : ℝ → ℝ := fun t ↦ g (max (-1) (min 1 t))
    have hg_clamp_cont : Continuous g_clamp :=
      hcont_g.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hg_clamp_eq : ∀ t ∈ Icc (-1 : ℝ) 1, g_clamp t = g t := fun t ht ↦ by
      simp only [g_clamp, min_eq_right ht.2, max_eq_right ht.1]
    have hderiv_sin : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt Real.sin (Real.cos θ) θ := fun θ _ ↦ Real.hasDerivAt_sin θ
    have hcont_cos : ContinuousOn Real.cos (uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
      Real.continuous_cos.continuousOn
    have hres := intervalIntegral.integral_comp_mul_deriv
      (f := Real.sin) (f' := Real.cos) (g := g_clamp)
      hderiv_sin hcont_cos hg_clamp_cont
    simp only [Real.sin_neg, Real.sin_pi_div_two] at hres
    have hlhs : ∫ t in (-1 : ℝ)..(1 : ℝ), g t = ∫ t in (-1 : ℝ)..(1 : ℝ), g_clamp t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact (hg_clamp_eq t ht).symm
    rw [hlhs, ← hres]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Function.comp_apply,
      hg_clamp_eq (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩]
  have htrig_id : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      g (Real.sin θ) * Real.cos θ = -(Real.sin θ + s) - Real.cos φ * g (Real.sin θ) := by
    intro θ hθ
    by_cases hθφ : θ = φ
    · subst hθφ
      simp only [g, hsin_φ, ↓reduceIte, ← hcos_φ_eq]
      field_simp [hcos_φ_pos.ne']
      ring
    · have hsin_ne : Real.sin θ ≠ s := by
        rw [← hsin_φ]
        exact fun heq ↦ hθφ (Real.injOn_sin hθ hφ_Icc heq)
      have hsqrt_cos : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
        rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc hθ)]
      have hgθ : g (Real.sin θ) = (Real.cos θ - Real.cos φ) / (Real.sin θ - s) := by
        simp only [g, hsin_ne, ↓reduceIte, hsqrt_cos, hcos_φ_eq]
      rw [hgθ]
      have hden : Real.sin θ - s ≠ 0 := sub_ne_zero.mpr hsin_ne
      have hpyth : Real.cos θ ^ 2 - Real.cos φ ^ 2 = -(Real.sin θ ^ 2 - s ^ 2) := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 := Real.sin_sq_add_cos_sq φ
        rw [hsin_φ] at h2
        linarith
      field_simp [hden]
      linear_combination hpyth
  have hg_sin_cont : ContinuousOn (fun θ : ℝ ↦ g (Real.sin θ))
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hcont_g.comp Real.continuous_sin.continuousOn fun θ _ ↦
      ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  have hint_g_sin : ∀ {u v : ℝ}, -(Real.pi / 2) ≤ u → u ≤ v → v ≤ Real.pi / 2 →
      IntervalIntegrable (fun θ : ℝ ↦ g (Real.sin θ)) volume u v := by
    intro u v hu huv hv
    refine (hg_sin_cont.mono (uIcc_subset_Icc ?_ ?_)).intervalIntegrable <;>
      simp [mem_Icc] <;> constructor <;> linarith
  have hlim_gsin : Tendsto (fun ε : ℝ ↦
      (∫ θ in (-(Real.pi / 2))..(φ - ε), g (Real.sin θ)) +
        (∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin θ))) := by
    have hcont_prim : ContinuousOn (fun x : ℝ ↦ ∫ θ in (-(Real.pi / 2))..x, g (Real.sin θ))
        (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      (intervalIntegral.continuousOn_primitive (μ := volume) hg_sin_cont.integrableOn_Icc).congr
        fun x hx ↦ intervalIntegral.integral_of_le hx.1
    have hcont_at : ContinuousAt (fun x : ℝ ↦ ∫ θ in (-(Real.pi / 2))..x, g (Real.sin θ)) φ :=
      hcont_prim.continuousAt (Icc_mem_nhds hφ_mem.1 hφ_mem.2)
    have hL : Tendsto (fun ε : ℝ ↦ ∫ θ in (-(Real.pi / 2))..(φ - ε), g (Real.sin θ))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ θ in (-(Real.pi / 2))..φ, g (Real.sin θ))) := by
      have hsub_t : Tendsto (fun ε : ℝ ↦ φ - ε) (nhdsWithin 0 (Ioi 0)) (𝓝 φ) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := φ)).sub hid_within
      exact hcont_at.tendsto.comp hsub_t
    have hR : Tendsto (fun ε : ℝ ↦ ∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ((∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin θ)) -
          (∫ θ in (-(Real.pi / 2))..φ, g (Real.sin θ)))) := by
      have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ)) =
            (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin θ)) -
              (∫ θ in (-(Real.pi / 2))..(φ + ε), g (Real.sin θ)) := by
        filter_upwards
          [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hφ_mem.1) (sub_pos.mpr hφ_mem.2))] with ε hε
        have hε0 : 0 < ε := hε.1
        have hε2 : ε < Real.pi / 2 - φ := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hpe1 : -(Real.pi / 2) ≤ φ + ε := by linarith [hφ_mem.1]
        have hpe2 : φ + ε ≤ Real.pi / 2 := by linarith
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint_g_sin (le_refl _) hpe1 hpe2) (hint_g_sin hpe1 hpe2 (le_refl _))
        linarith
      have hadd_t : Tendsto (fun ε : ℝ ↦ φ + ε) (nhdsWithin 0 (Ioi 0)) (𝓝 φ) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := φ)).add hid_within
      exact (tendsto_const_nhds.sub (hcont_at.tendsto.comp hadd_t)).congr'
        (Filter.EventuallyEq.symm hev_eq)
    simpa only [add_sub_cancel] using hL.add hR
  have hlim_gsin_val : Tendsto (fun ε : ℝ ↦
      (∫ θ in (-(Real.pi / 2))..(φ - ε), g (Real.sin θ)) +
        (∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((1 - s) / (1 + s)))) := by
    have hδ : 0 < min (φ - -(Real.pi / 2)) (Real.pi / 2 - φ) :=
      lt_min (sub_pos.mpr hφ_mem.1) (sub_pos.mpr hφ_mem.2)
    have hformula : ∀ ε ∈ Ioo (0 : ℝ) (min (φ - -(Real.pi / 2)) (Real.pi / 2 - φ)),
        (∫ θ in (-(Real.pi / 2))..(φ - ε), g (Real.sin θ)) +
          (∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ)) =
        Real.log ((1 - s) / (1 + s)) +
          Real.log ((s - Real.sin (φ - ε)) / (Real.sin (φ + ε) - s)) -
          Real.log (Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2)) := by
      intro ε hε
      have hε0 : 0 < ε := hε.1
      have hεL : ε < φ - -(Real.pi / 2) := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hεR : ε < Real.pi / 2 - φ := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hpeL : -(Real.pi / 2) ≤ φ - ε := by linarith
      have hpeR : φ + ε ≤ Real.pi / 2 := by linarith
      have hsin_lt_s : ∀ {θ : ℝ}, θ ∈ Icc (-(Real.pi / 2)) (φ - ε) → Real.sin θ < s := by
        intro θ hθ
        rw [← hsin_φ]
        exact sin_strictMonoOn_Icc ⟨hθ.1, by linarith [hθ.2]⟩ hφ_Icc (by linarith [hθ.2])
      have hs_lt_sin : ∀ {θ : ℝ}, θ ∈ Icc (φ + ε) (Real.pi / 2) → s < Real.sin θ := by
        intro θ hθ
        rw [← hsin_φ]
        exact sin_strictMonoOn_Icc hφ_Icc ⟨by linarith [hθ.1], hθ.2⟩ (by linarith [hθ.1])
      have hL_sin : ∫ θ in (-(Real.pi / 2))..(φ - ε), Real.cos θ / (Real.sin θ - s) =
          Real.log (s - Real.sin (φ - ε)) - Real.log (1 + s) := by
        have hderiv : ∀ θ ∈ uIcc (-(Real.pi / 2)) (φ - ε),
            HasDerivAt (fun u : ℝ ↦ Real.log (s - Real.sin u))
              (Real.cos θ / (Real.sin θ - s)) θ := by
          intro θ hθ
          rw [uIcc_of_le hpeL] at hθ
          have hlt := hsin_lt_s hθ
          have hpos : 0 < s - Real.sin θ := sub_pos.mpr hlt
          convert ((Real.hasDerivAt_sin θ).const_sub s).log hpos.ne' using 1
          field_simp [hpos.ne', (sub_ne_zero.mpr hlt.ne)]; ring
        have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ / (Real.sin θ - s)) volume
            (-(Real.pi / 2)) (φ - ε) := by
          refine (Real.continuous_cos.continuousOn.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeL] at hθ
          exact sub_ne_zero.mpr (hsin_lt_s hθ).ne
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
          Real.sin_neg, Real.sin_pi_div_two]
        ring_nf
      have hR_sin : ∫ θ in (φ + ε)..(Real.pi / 2), Real.cos θ / (Real.sin θ - s) =
          Real.log (1 - s) - Real.log (Real.sin (φ + ε) - s) := by
        have hderiv : ∀ θ ∈ uIcc (φ + ε) (Real.pi / 2),
            HasDerivAt (fun u : ℝ ↦ Real.log (Real.sin u - s))
              (Real.cos θ / (Real.sin θ - s)) θ := by
          intro θ hθ
          rw [uIcc_of_le hpeR] at hθ
          have hpos : 0 < Real.sin θ - s := sub_pos.mpr (hs_lt_sin hθ)
          convert ((Real.hasDerivAt_sin θ).sub_const s).log hpos.ne' using 1
        have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ / (Real.sin θ - s)) volume
            (φ + ε) (Real.pi / 2) := by
          refine (Real.continuous_cos.continuousOn.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeR] at hθ
          exact sub_ne_zero.mpr (hs_lt_sin hθ).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_pi_div_two]
      have hL_cos : ∫ θ in (-(Real.pi / 2))..(φ - ε), Real.cos φ / (Real.sin θ - s) =
          Real.log (Real.sin (ε / 2) / Real.cos (φ - ε / 2)) := by
        have hderiv : ∀ θ ∈ uIcc (-(Real.pi / 2)) (φ - ε),
            HasDerivAt (fun u : ℝ ↦ Real.log (Real.sin ((φ - u) / 2) / Real.cos ((u + φ) / 2)))
              (Real.cos φ / (Real.sin θ - s)) θ := by
          intro θ hθ
          rw [uIcc_of_le hpeL] at hθ
          have hsin_pos : 0 < Real.sin ((φ - θ) / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, hφ_mem.2])
          have hcos_pos : 0 < Real.cos ((θ + φ) / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hφ_mem.1], by linarith [hθ.2, hφ_mem.2]⟩
          have hd_num : HasDerivAt (fun u : ℝ ↦ Real.sin ((φ - u) / 2))
              (Real.cos ((φ - θ) / 2) * (-1 / 2)) θ :=
            (((hasDerivAt_id' θ).const_sub φ).div_const 2).sin
          have hd_den : HasDerivAt (fun u : ℝ ↦ Real.cos ((u + φ) / 2))
              (-Real.sin ((θ + φ) / 2) * (1 / 2)) θ :=
            (((hasDerivAt_id' θ).add_const φ).div_const 2).cos
          have hd_quot := (hd_num.div hd_den hcos_pos.ne').log (div_pos hsin_pos hcos_pos).ne'
          convert hd_quot using 1
          have hlt := hsin_lt_s hθ
          have htrig : 2 * (Real.sin ((φ - θ) / 2) * Real.cos ((θ + φ) / 2)) = s - Real.sin θ := by
            rw [← hsin_φ]
            have h2 := Real.sin_add_sin φ θ
            have h3 := Real.sin_sub_sin φ θ
            have hhalf1 : (φ + θ) / 2 = (θ + φ) / 2 := by ring
            rw [hhalf1] at h2 h3
            linarith
          have hnum_id : Real.cos ((φ - θ) / 2) * Real.cos ((θ + φ) / 2) -
              Real.sin ((φ - θ) / 2) * Real.sin ((θ + φ) / 2) = Real.cos φ := by
            have hcos := Real.cos_add ((φ - θ) / 2) ((θ + φ) / 2)
            have harg : (φ - θ) / 2 + (θ + φ) / 2 = φ := by ring
            rw [harg] at hcos; exact hcos.symm
          simp only [Pi.div_apply]
          field_simp [hsin_pos.ne', hcos_pos.ne', (sub_ne_zero.mpr hlt.ne)]
          nlinarith [htrig, hnum_id]
        have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos φ / (Real.sin θ - s)) volume
            (-(Real.pi / 2)) (φ - ε) := by
          refine (continuousOn_const.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeL] at hθ
          exact sub_ne_zero.mpr (hsin_lt_s hθ).ne
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have htop : (φ - (φ - ε)) / 2 = ε / 2 := by ring
        have htop2 : (φ - ε + φ) / 2 = φ - ε / 2 := by ring
        have hbot :
            Real.sin ((φ - -(Real.pi / 2)) / 2) / Real.cos ((-(Real.pi / 2) + φ) / 2) = 1 := by
          have ha2 :
              Real.sin ((φ - -(Real.pi / 2)) / 2) = Real.cos ((-(Real.pi / 2) + φ) / 2) := by
            rw [← Real.cos_neg, ← Real.sin_pi_div_two_sub]
            congr 1; ring
          have hcos_pos : 0 < Real.cos ((-(Real.pi / 2) + φ) / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩
          rw [ha2, div_self hcos_pos.ne']
        rw [htop, htop2, hbot, Real.log_one, sub_zero]
      have hR_cos : ∫ θ in (φ + ε)..(Real.pi / 2), Real.cos φ / (Real.sin θ - s) =
          -Real.log (Real.sin (ε / 2) / Real.cos (φ + ε / 2)) := by
        have hderiv : ∀ θ ∈ uIcc (φ + ε) (Real.pi / 2),
            HasDerivAt (fun u : ℝ ↦ Real.log (Real.sin ((u - φ) / 2) / Real.cos ((u + φ) / 2)))
              (Real.cos φ / (Real.sin θ - s)) θ := by
          intro θ hθ
          rw [uIcc_of_le hpeR] at hθ
          have hsin_pos : 0 < Real.sin ((θ - φ) / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hφ_mem.1])
          have hcos_pos : 0 < Real.cos ((θ + φ) / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hφ_mem.1], by linarith [hθ.2, hφ_mem.2]⟩
          have hd_num : HasDerivAt (fun u : ℝ ↦ Real.sin ((u - φ) / 2))
              (Real.cos ((θ - φ) / 2) * (1 / 2)) θ :=
            (((hasDerivAt_id' θ).sub_const φ).div_const 2).sin
          have hd_den : HasDerivAt (fun u : ℝ ↦ Real.cos ((u + φ) / 2))
              (-Real.sin ((θ + φ) / 2) * (1 / 2)) θ :=
            (((hasDerivAt_id' θ).add_const φ).div_const 2).cos
          have hd_quot := (hd_num.div hd_den hcos_pos.ne').log (div_pos hsin_pos hcos_pos).ne'
          convert hd_quot using 1
          have hgt := hs_lt_sin hθ
          have htrig : 2 * (Real.sin ((θ - φ) / 2) * Real.cos ((θ + φ) / 2)) = Real.sin θ - s := by
            rw [← hsin_φ]
            linarith [Real.sin_sub_sin θ φ]
          have hnum_id : Real.cos ((θ - φ) / 2) * Real.cos ((θ + φ) / 2) +
              Real.sin ((θ - φ) / 2) * Real.sin ((θ + φ) / 2) = Real.cos φ := by
            have hcos := Real.cos_sub ((θ + φ) / 2) ((θ - φ) / 2)
            have harg : (θ + φ) / 2 - (θ - φ) / 2 = φ := by ring
            rw [harg] at hcos
            linarith [hcos]
          simp only [Pi.div_apply]
          field_simp [hsin_pos.ne', hcos_pos.ne', (sub_ne_zero.mpr hgt.ne')]
          nlinarith [htrig, hnum_id]
        have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos φ / (Real.sin θ - s)) volume
            (φ + ε) (Real.pi / 2) := by
          refine (continuousOn_const.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeR] at hθ
          exact sub_ne_zero.mpr (hs_lt_sin hθ).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hbot : (φ + ε - φ) / 2 = ε / 2 := by ring
        have hbot2 : (φ + ε + φ) / 2 = φ + ε / 2 := by ring
        have htop : Real.sin ((Real.pi / 2 - φ) / 2) / Real.cos ((Real.pi / 2 + φ) / 2) = 1 := by
          have ha2 : Real.sin ((Real.pi / 2 - φ) / 2) = Real.cos ((Real.pi / 2 + φ) / 2) := by
            rw [← Real.sin_pi_div_two_sub]
            congr 1; ring
          have hcos_pos : 0 < Real.cos ((Real.pi / 2 + φ) / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_mem.1], by linarith [hφ_mem.2]⟩
          rw [ha2, div_self hcos_pos.ne']
        rw [hbot, hbot2, htop, Real.log_one, zero_sub]
      have hsplitL : ∫ θ in (-(Real.pi / 2))..(φ - ε), g (Real.sin θ) =
          (∫ θ in (-(Real.pi / 2))..(φ - ε), Real.cos θ / (Real.sin θ - s)) -
            (∫ θ in (-(Real.pi / 2))..(φ - ε), Real.cos φ / (Real.sin θ - s)) := by
        have hcongr : EqOn (fun θ ↦ g (Real.sin θ))
            (fun θ ↦ Real.cos θ / (Real.sin θ - s) - Real.cos φ / (Real.sin θ - s))
            (uIcc (-(Real.pi / 2)) (φ - ε)) := by
          intro θ hθ
          rw [uIcc_of_le hpeL] at hθ
          have hlt := hsin_lt_s hθ
          have hsqrt_cos : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
            rw [← Real.cos_sq',
              Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩)]
          simp only [g, hlt.ne, ↓reduceIte, hsqrt_cos, hcos_φ_eq]
          ring
        rw [intervalIntegral.integral_congr hcongr]
        refine intervalIntegral.integral_sub ?_ ?_
        · refine (Real.continuous_cos.continuousOn.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeL] at hθ
          exact sub_ne_zero.mpr (hsin_lt_s hθ).ne
        · refine (continuousOn_const.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeL] at hθ
          exact sub_ne_zero.mpr (hsin_lt_s hθ).ne
      have hsplitR : ∫ θ in (φ + ε)..(Real.pi / 2), g (Real.sin θ) =
          (∫ θ in (φ + ε)..(Real.pi / 2), Real.cos θ / (Real.sin θ - s)) -
            (∫ θ in (φ + ε)..(Real.pi / 2), Real.cos φ / (Real.sin θ - s)) := by
        have hcongr : EqOn (fun θ ↦ g (Real.sin θ))
            (fun θ ↦ Real.cos θ / (Real.sin θ - s) - Real.cos φ / (Real.sin θ - s))
            (uIcc (φ + ε) (Real.pi / 2)) := by
          intro θ hθ
          rw [uIcc_of_le hpeR] at hθ
          have hgt := hs_lt_sin hθ
          have hsqrt_cos : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
            rw [← Real.cos_sq',
              Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
          simp only [g, hgt.ne', ↓reduceIte, hsqrt_cos, hcos_φ_eq]
          ring
        rw [intervalIntegral.integral_congr hcongr]
        refine intervalIntegral.integral_sub ?_ ?_
        · refine (Real.continuous_cos.continuousOn.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeR] at hθ
          exact sub_ne_zero.mpr (hs_lt_sin hθ).ne'
        · refine (continuousOn_const.div
            (Real.continuous_sin.sub continuous_const).continuousOn
            fun θ hθ ↦ ?_).intervalIntegrable
          rw [uIcc_of_le hpeR] at hθ
          exact sub_ne_zero.mpr (hs_lt_sin hθ).ne'
      rw [hsplitL, hsplitR, hL_sin, hR_sin, hL_cos, hR_cos]
      have hpos1 : 0 < s - Real.sin (φ - ε) := by
        rw [← hsin_φ]
        exact sub_pos.mpr (sin_strictMonoOn_Icc ⟨by linarith, by linarith⟩ hφ_Icc (by linarith))
      have hpos2 : 0 < Real.sin (φ + ε) - s := by
        rw [← hsin_φ]
        exact sub_pos.mpr (sin_strictMonoOn_Icc hφ_Icc ⟨by linarith, by linarith⟩ (by linarith))
      have hsin_half : 0 < Real.sin (ε / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hcos_m : 0 < Real.cos (φ - ε / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcos_p : 0 < Real.cos (φ + ε / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.log_div h1s.ne' hs1'.ne', Real.log_div hpos1.ne' hpos2.ne',
        Real.log_div hcos_p.ne' hcos_m.ne', Real.log_div hsin_half.ne' hcos_m.ne',
        Real.log_div hsin_half.ne' hcos_p.ne']
      ring
    have hlim_ratio1 : Tendsto
        (fun ε : ℝ ↦ Real.log ((s - Real.sin (φ - ε)) / (Real.sin (φ + ε) - s)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hev_rat : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (s - Real.sin (φ - ε)) / (Real.sin (φ + ε) - s) =
            Real.cos (φ - ε / 2) / Real.cos (φ + ε / 2) := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        have hε0 : 0 < ε := hε.1
        have hεL : ε < φ - -(Real.pi / 2) := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hεR : ε < Real.pi / 2 - φ := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hsin_half : Real.sin (ε / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
        have hcos_p : Real.cos (φ + ε / 2) ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
        have hnum : s - Real.sin (φ - ε) = 2 * Real.sin (ε / 2) * Real.cos (φ - ε / 2) := by
          rw [← hsin_φ]
          have h := Real.sin_sub_sin φ (φ - ε)
          have ha1 : (φ - (φ - ε)) / 2 = ε / 2 := by ring
          have ha2 : (φ + (φ - ε)) / 2 = φ - ε / 2 := by ring
          rw [ha1, ha2] at h; exact h
        have hden : Real.sin (φ + ε) - s = 2 * Real.sin (ε / 2) * Real.cos (φ + ε / 2) := by
          rw [← hsin_φ]
          have h := Real.sin_sub_sin (φ + ε) φ
          have ha1 : (φ + ε - φ) / 2 = ε / 2 := by ring
          have ha2 : (φ + ε + φ) / 2 = φ + ε / 2 := by ring
          rw [ha1, ha2] at h; exact h
        rw [hnum, hden]
        field_simp [hsin_half, hcos_p]
      have hcos_lim : Tendsto (fun ε : ℝ ↦ Real.cos (φ - ε / 2) / Real.cos (φ + ε / 2))
          (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
        have h1 : Tendsto (fun ε : ℝ ↦ Real.cos (φ - ε / 2) / Real.cos (φ + ε / 2))
            (𝓝 0) (𝓝 (Real.cos (φ - 0 / 2) / Real.cos (φ + 0 / 2))) := by
          refine ContinuousAt.tendsto (ContinuousAt.div ?_ ?_ ?_)
          · fun_prop
          · fun_prop
          · simp [hcos_φ_pos.ne']
        simp only [zero_div, sub_zero, add_zero, div_self hcos_φ_pos.ne'] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds h1
      have hlog1 : Tendsto (fun ε : ℝ ↦ Real.log (Real.cos (φ - ε / 2) / Real.cos (φ + ε / 2)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hcos_lim
      rw [Real.log_one] at hlog1
      refine hlog1.congr' ((Filter.EventuallyEq.symm hev_rat).mono fun ε h ↦ ?_)
      dsimp only at h
      rw [h]
    have hlim_ratio2 : Tendsto
        (fun ε : ℝ ↦ Real.log (Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have hcos_lim : Tendsto (fun ε : ℝ ↦ Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2))
          (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
        have h1 : Tendsto (fun ε : ℝ ↦ Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2))
            (𝓝 0) (𝓝 (Real.cos (φ + 0 / 2) / Real.cos (φ - 0 / 2))) := by
          refine ContinuousAt.tendsto (ContinuousAt.div ?_ ?_ ?_)
          · fun_prop
          · fun_prop
          · simp [hcos_φ_pos.ne']
        simp only [zero_div, sub_zero, add_zero, div_self hcos_φ_pos.ne'] at h1
        exact tendsto_nhdsWithin_of_tendsto_nhds h1
      have hlog1 : Tendsto (fun ε : ℝ ↦ Real.log (Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hcos_lim
      rwa [Real.log_one] at hlog1
    have hcomb : Tendsto (fun ε : ℝ ↦
        Real.log ((1 - s) / (1 + s)) +
          Real.log ((s - Real.sin (φ - ε)) / (Real.sin (φ + ε) - s)) -
          Real.log (Real.cos (φ + ε / 2) / Real.cos (φ - ε / 2)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((1 - s) / (1 + s)))) := by
      simpa using (tendsto_const_nhds.add hlim_ratio1).sub hlim_ratio2
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (hformula ε hε).symm
  have hint_gsin_eq : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g (Real.sin θ) =
      Real.log ((1 - s) / (1 + s)) :=
    tendsto_nhds_unique hlim_gsin hlim_gsin_val
  have hg_val : ∫ t in (-1 : ℝ)..(1 : ℝ), g t =
      -Real.pi * s - Real.sqrt (1 - s ^ 2) * Real.log ((1 - s) / (1 + s)) := by
    rw [hchange]
    have hcongr : EqOn (fun θ : ℝ ↦ g (Real.sin θ) * Real.cos θ)
        (fun θ : ℝ ↦ -(Real.sin θ + s) - Real.cos φ * g (Real.sin θ))
        (uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact htrig_id θ hθ
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub
        (f := fun θ : ℝ ↦ -(Real.sin θ + s))
        (g := fun θ : ℝ ↦ Real.cos φ * g (Real.sin θ))
        ((Real.continuous_sin.add continuous_const).neg.intervalIntegrable _ _)
        ((hint_g_sin (le_refl _) (by linarith [Real.pi_pos]) (le_refl _)).const_mul _),
      intervalIntegral.integral_const_mul, hint_gsin_eq, hcos_φ_eq]
    have hlin_int : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), -(Real.sin θ + s) = -Real.pi * s := by
      have hd : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
          HasDerivAt (fun u : ℝ ↦ Real.cos u - s * u) (-(Real.sin θ + s)) θ := by
        intro θ _
        convert ((Real.hasDerivAt_cos θ).sub ((hasDerivAt_id' θ).const_mul s)) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.add continuous_const).neg.intervalIntegrable _ _)]
      simp [Real.cos_neg, Real.cos_pi_div_two]
      ring
    rw [hlin_int]
  have hsplit_pv : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ t in (-1 : ℝ)..(s - ε), Real.sqrt (1 - t ^ 2) / (t - s)) +
        (∫ t in (s + ε)..(1 : ℝ), Real.sqrt (1 - t ^ 2) / (t - s)) =
      ((∫ t in (-1 : ℝ)..(s - ε), g t) + (∫ t in (s + ε)..(1 : ℝ), g t)) +
        Real.sqrt (1 - s ^ 2) *
          ((∫ t in (-1 : ℝ)..(s - ε), 1 / (t - s)) + (∫ t in (s + ε)..(1 : ℝ), 1 / (t - s))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs1' h1s)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 + s := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < 1 - s := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hL : ∫ t in (-1 : ℝ)..(s - ε), Real.sqrt (1 - t ^ 2) / (t - s) =
        (∫ t in (-1 : ℝ)..(s - ε), g t) +
          Real.sqrt (1 - s ^ 2) * ∫ t in (-1 : ℝ)..(s - ε), 1 / (t - s) := by
      have hsε1 : -1 ≤ s - ε := by linarith
      have hsε2 : s - ε ≤ 1 := by linarith
      have hcongr : EqOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) / (t - s))
          (fun t : ℝ ↦ g t + Real.sqrt (1 - s ^ 2) * (1 / (t - s)))
          (uIcc (-1 : ℝ) (s - ε)) := by
        intro t ht
        rw [uIcc_of_le hsε1] at ht
        have hts : t ≠ s := by linarith [ht.2]
        simp only [g, hts, ↓reduceIte]; ring
      have hdiv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - s)) volume (-1) (s - ε) := by
        refine (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ?_).intervalIntegrable
        rw [uIcc_of_le hsε1] at ht
        change t - s ≠ 0; linarith [ht.2]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := g)
          (g := fun t : ℝ ↦ Real.sqrt (1 - s ^ 2) * (1 / (t - s)))
          (hint_g_sub (le_refl _) hsε1 hsε2) (hdiv_int.const_mul _),
        intervalIntegral.integral_const_mul]
    have hR : ∫ t in (s + ε)..(1 : ℝ), Real.sqrt (1 - t ^ 2) / (t - s) =
        (∫ t in (s + ε)..(1 : ℝ), g t) +
          Real.sqrt (1 - s ^ 2) * ∫ t in (s + ε)..(1 : ℝ), 1 / (t - s) := by
      have hsε1 : s + ε ≤ 1 := by linarith
      have hsε2 : -1 ≤ s + ε := by linarith
      have hcongr : EqOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) / (t - s))
          (fun t : ℝ ↦ g t + Real.sqrt (1 - s ^ 2) * (1 / (t - s)))
          (uIcc (s + ε) (1 : ℝ)) := by
        intro t ht
        rw [uIcc_of_le hsε1] at ht
        have hts : t ≠ s := by linarith [ht.1]
        simp only [g, hts, ↓reduceIte]; ring
      have hdiv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - s)) volume (s + ε) 1 := by
        refine (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ?_).intervalIntegrable
        rw [uIcc_of_le hsε1] at ht
        change t - s ≠ 0; linarith [ht.1]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := g)
          (g := fun t : ℝ ↦ Real.sqrt (1 - s ^ 2) * (1 / (t - s)))
          (hint_g_sub hsε2 hsε1 (le_refl _)) (hdiv_int.const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hL, hR]; ring
  have htot := hlim_g.add
    ((tendsto_const_nhds (x := Real.sqrt (1 - s ^ 2))).mul (pv_inv_sub_symmetric hs1 hs2))
  rw [hg_val] at htot
  have hcancel : -Real.pi * s - Real.sqrt (1 - s ^ 2) * Real.log ((1 - s) / (1 + s)) +
      Real.sqrt (1 - s ^ 2) * Real.log ((1 - s) / (1 + s)) = -Real.pi * s := by ring
  rw [hcancel] at htot
  exact htot.congr' (Filter.EventuallyEq.symm hsplit_pv)

private lemma integral_comp_mul_deriv_complex {u v : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ uIcc u v, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (uIcc u v)) (hg : Continuous g) :
    ∫ x in u..v, g (f x) * (f' x : ℂ) = ∫ y in f u..f v, g y := by
  have hint_prod : IntervalIntegrable (fun x : ℝ ↦ g (f x) * (f' x : ℂ)) volume u v :=
    ((hg.comp_continuousOn (HasDerivAt.continuousOn hf)).mul
      (Complex.continuous_ofReal.comp_continuousOn hf')).intervalIntegrable
  have hint_g : IntervalIntegrable g volume (f u) (f v) := hg.intervalIntegrable _ _
  have hre := intervalIntegral.integral_comp_mul_deriv
    (f := f) (f' := f') (g := fun y : ℝ ↦ (g y).re) hf hf' (Complex.continuous_re.comp hg)
  have him := intervalIntegral.integral_comp_mul_deriv
    (f := f) (f' := f') (g := fun y : ℝ ↦ (g y).im) hf hf' (Complex.continuous_im.comp hg)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_prod,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_g]
    simp only [Complex.reCLM_apply, ← hre]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.mul_re]
  · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hint_prod,
      ← Complex.imCLM.intervalIntegral_comp_comm hint_g]
    simp only [Complex.imCLM_apply, ← him]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Complex.mul_im]

/-- Pointwise finite Hilbert transform of $u_1(x) = 2i\sqrt{(x - a)(b - x)}$ on $(a, b)$:
$(A_\Omega u_1)(x) = -2x + a + b$. -/
theorem finiteHilbertApply_exactSol1 {a b x : ℝ} (hx : x ∈ Ioo a b) :
    finiteHilbertApply a b (exactSol1 a b) x = -2 * x + a + b := by
  have hab : a < b := hx.1.trans hx.2
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hr : 0 < r := by simp only [r]; linarith
  set s : ℝ := (x - m) / r
  have hs1 : -1 < s := by
    have h1 : -r < x - m := by simp only [m, r]; linarith [hx.1]
    simp only [s]; rw [lt_div_iff₀ hr]; linarith
  have hs2 : s < 1 := by
    have h1 : x - m < r := by simp only [m, r]; linarith [hx.2]
    simp only [s]; rw [div_lt_iff₀ hr]; linarith
  have hlim_unit := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (pv_sqrt_unit_interval hs1 hs2)).const_mul (2 * Complex.I * (r : ℂ))
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), exactSol1 a b y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol1 a b y / ((y : ℂ) - x)) =
      (2 * Complex.I * (r : ℂ)) *
        (((∫ t in (-1 : ℝ)..(s - ε / r), Real.sqrt (1 - t ^ 2) / (t - s)) +
          (∫ t in (s + ε / r)..(1 : ℝ), Real.sqrt (1 - t ^ 2) / (t - s)) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hbot : m + r * (-1 : ℝ) = a := by simp only [m, r]; ring
    have htopL : m + r * (s - ε / r) = x - ε := by simp only [s]; field_simp [hr.ne']; ring
    have hbotR : m + r * (s + ε / r) = x + ε := by simp only [s]; field_simp [hr.ne']; ring
    have htopR : m + r * (1 : ℝ) = b := by simp only [m, r]; ring
    have hsL_le : (-1 : ℝ) ≤ s - ε / r := by
      have h1 : ε < (s + 1) * r := by
        have : (s + 1) * r = x - a := by simp only [s, m, r]; field_simp [hr.ne']; ring
        linarith
      linarith [(div_lt_iff₀ hr).mpr h1]
    have hsR_le : s + ε / r ≤ (1 : ℝ) := by
      have h1 : ε < (1 - s) * r := by
        have : (1 - s) * r = b - x := by simp only [s, m, r]; field_simp [hr.ne']; ring
        linarith
      linarith [(div_lt_iff₀ hr).mpr h1]
    have hnum_cont : Continuous (fun w : ℝ ↦ exactSol1 a b w) := by
      rw [show (fun w : ℝ ↦ exactSol1 a b w) =
          fun w : ℝ ↦ 2 * Complex.I * (Real.sqrt ((w - a) * (b - w)) : ℂ) by
        ext w; exact exactSol1_def a b w]
      exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((continuous_id.sub continuous_const).mul
          (continuous_const.sub continuous_id)))).const_mul (2 * Complex.I)
    have hL : ∫ y in a..(x - ε), exactSol1 a b y / ((y : ℂ) - x) =
        (2 * Complex.I * (r : ℂ)) *
          ((∫ t in (-1 : ℝ)..(s - ε / r), Real.sqrt (1 - t ^ 2) / (t - s) : ℝ) : ℂ) := by
      have hderiv : ∀ t ∈ uIcc (-1 : ℝ) (s - ε / r),
          HasDerivAt (fun u : ℝ ↦ m + r * u) r t := fun t _ ↦ by
        convert (((hasDerivAt_id' t).const_mul r).const_add m) using 1; ring
      set gL : ℝ → ℂ := fun y : ℝ ↦ exactSol1 a b y / (((min y (x - ε) : ℝ) : ℂ) - x)
      have hgL_cont : Continuous gL := by
        refine hnum_cont.div ((Complex.continuous_ofReal.comp
          (continuous_id.min continuous_const)).sub continuous_const) fun y ↦ ?_
        exact_mod_cast (show min y (x - ε) - x ≠ 0 by linarith [min_le_right y (x - ε)])
      have hcongr_gL : EqOn (fun y : ℝ ↦ exactSol1 a b y / ((y : ℂ) - x)) gL
          (uIcc a (x - ε)) := by
        intro y hy; rw [uIcc_of_le (by linarith)] at hy; simp only [gL, min_eq_left hy.2]
      have hcomp := integral_comp_mul_deriv_complex
        (f := fun u : ℝ ↦ m + r * u) (f' := fun _ : ℝ ↦ r) (g := gL)
        hderiv continuousOn_const hgL_cont
      rw [hbot, htopL, ← intervalIntegral.integral_congr hcongr_gL] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_ofReal]
      have hcongr : EqOn
          (fun t : ℝ ↦ gL (m + r * t) * (r : ℂ))
          (fun t : ℝ ↦ (2 * Complex.I * (r : ℂ)) *
            ((Real.sqrt (1 - t ^ 2) / (t - s) : ℝ) : ℂ))
          (uIcc (-1 : ℝ) (s - ε / r)) := by
        intro t ht
        rw [uIcc_of_le hsL_le] at ht
        have hle_xe : m + r * t ≤ x - ε := by
          have h1 := mul_le_mul_of_nonneg_left ht.2 hr.le; linarith [htopL]
        have hprod : (m + r * t - a) * (b - (m + r * t)) = r ^ 2 * (1 - t ^ 2) := by
          simp only [m, r]; ring
        have hsqrt : Real.sqrt ((m + r * t - a) * (b - (m + r * t))) =
            r * Real.sqrt (1 - t ^ 2) := by
          rw [hprod, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        have hden : ((m + r * t : ℝ) : ℂ) - x = (r : ℂ) * ((t : ℂ) - s) := by
          have : m + r * t - x = r * (t - s) := by simp only [s]; field_simp [hr.ne']; ring
          exact_mod_cast this
        have hts : (t : ℂ) - s ≠ 0 := by
          exact_mod_cast (show t - s ≠ 0 by have : ε / r > 0 := div_pos hε0 hr; linarith [ht.2])
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        simp only [gL, min_eq_left hle_xe, exactSol1_def, hsqrt, hden]
        push_cast; field_simp [hrC, hts]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hR : ∫ y in (x + ε)..b, exactSol1 a b y / ((y : ℂ) - x) =
        (2 * Complex.I * (r : ℂ)) *
          ((∫ t in (s + ε / r)..(1 : ℝ), Real.sqrt (1 - t ^ 2) / (t - s) : ℝ) : ℂ) := by
      have hderiv : ∀ t ∈ uIcc (s + ε / r) (1 : ℝ),
          HasDerivAt (fun u : ℝ ↦ m + r * u) r t := fun t _ ↦ by
        convert (((hasDerivAt_id' t).const_mul r).const_add m) using 1; ring
      set gR : ℝ → ℂ := fun y : ℝ ↦ exactSol1 a b y / (((max y (x + ε) : ℝ) : ℂ) - x)
      have hgR_cont : Continuous gR := by
        refine hnum_cont.div ((Complex.continuous_ofReal.comp
          (continuous_id.max continuous_const)).sub continuous_const) fun y ↦ ?_
        exact_mod_cast (show max y (x + ε) - x ≠ 0 by linarith [le_max_right y (x + ε)])
      have hcongr_gR : EqOn (fun y : ℝ ↦ exactSol1 a b y / ((y : ℂ) - x)) gR
          (uIcc (x + ε) b) := by
        intro y hy; rw [uIcc_of_le (by linarith)] at hy; simp only [gR, max_eq_left hy.1]
      have hcomp := integral_comp_mul_deriv_complex
        (f := fun u : ℝ ↦ m + r * u) (f' := fun _ : ℝ ↦ r) (g := gR)
        hderiv continuousOn_const hgR_cont
      rw [hbotR, htopR, ← intervalIntegral.integral_congr hcongr_gR] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_ofReal]
      have hcongr : EqOn
          (fun t : ℝ ↦ gR (m + r * t) * (r : ℂ))
          (fun t : ℝ ↦ (2 * Complex.I * (r : ℂ)) *
            ((Real.sqrt (1 - t ^ 2) / (t - s) : ℝ) : ℂ))
          (uIcc (s + ε / r) (1 : ℝ)) := by
        intro t ht
        rw [uIcc_of_le hsR_le] at ht
        have hge_xe : x + ε ≤ m + r * t := by
          have h1 := mul_le_mul_of_nonneg_left ht.1 hr.le; linarith [hbotR]
        have hprod : (m + r * t - a) * (b - (m + r * t)) = r ^ 2 * (1 - t ^ 2) := by
          simp only [m, r]; ring
        have hsqrt : Real.sqrt ((m + r * t - a) * (b - (m + r * t))) =
            r * Real.sqrt (1 - t ^ 2) := by
          rw [hprod, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        have hden : ((m + r * t : ℝ) : ℂ) - x = (r : ℂ) * ((t : ℂ) - s) := by
          have : m + r * t - x = r * (t - s) := by simp only [s]; field_simp [hr.ne']; ring
          exact_mod_cast this
        have hts : (t : ℂ) - s ≠ 0 := by
          exact_mod_cast (show t - s ≠ 0 by
            have : ε / r > 0 := div_pos hε0 hr
            linarith [ht.1])
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        simp only [gR, max_eq_left hge_xe, exactSol1_def, hsqrt, hden]
        push_cast; field_simp [hrC, hts]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rw [hL, hR, ← mul_add, ← Complex.ofReal_add]
  have hdiv_tendsto :
      Tendsto (fun ε : ℝ ↦ ε / r) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ε : ℝ ↦ ε / r) (𝓝 0) (𝓝 (0 / r)) := tendsto_id.div_const r
      rw [zero_div] at h0; exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · filter_upwards [self_mem_nhdsWithin] with ε hε; exact div_pos hε hr
  have hlim_full := (hlim_unit.comp hdiv_tendsto).congr' (Filter.EventuallyEq.symm hev)
  rw [finiteHilbertApply_def, cauchyPV_def, hlim_full.limUnder_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrs : r * s = x - m := by simp only [s]; field_simp [hr.ne']
  have hrsC : (r : ℂ) * (s : ℂ) = (x : ℂ) - m := by exact_mod_cast hrs
  have hm2 : (2 : ℂ) * (m : ℂ) = (a : ℂ) + (b : ℂ) := by simp only [m]; push_cast; ring
  push_cast
  field_simp [Complex.I_ne_zero, hpi]
  linear_combination -2 * hrsC + hm2

/-- Exact solution verification for Example 2: $(\lambda I - A_\Omega) u_1 = f_1$ on $(a, b)$. -/
theorem exactSol1_satisfies_sie (lam : ℂ) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    lam * exactSol1 a b x - finiteHilbertApply a b (exactSol1 a b) x = exactRhs1 lam a b x := by
  rw [finiteHilbertApply_exactSol1 hx]
  simp only [exactSol1_def, exactRhs1_def]
  ring

end Papers.arxiv_2303_13693
