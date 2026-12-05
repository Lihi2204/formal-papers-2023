module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13188.HarmonicBounds
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Harmonic Bohr and Bohr–Rogosinski Inequalities for $\tilde{G}^0_{\mathcal{H}}(\beta)$

Formalizes the extremal mapping $f_\beta$, the Koebe covering improvement on $[0, 1/3)$,
Allu–Halder's harmonic Bohr theorem (Theorem 3.4 `\label{B-theorem-3.1}`), and the generalized
harmonic Bohr–Rogosinski theorem (Theorem 3.5 `\label{B-thm-3.1}`) with Corollaries 3.1–3.3 from
Section 3 of Molla Basir Ahamed, *Generalized Bohr inequalities for certain classes of functions
and their applications*, `arXiv:2308.13188v1`, under standard Lean axioms.

## Main declarations

- `InClassGtilde0.of_le`: class monotonicity $\tilde{G}^0_{\mathcal{H}}(\beta_2) \subseteq
  \tilde{G}^0_{\mathcal{H}}(\beta_1)$ for $\beta_1 \le \beta_2$.
- `extremalHarmonicH`, `extremalHarmonicH_inClassGtilde0`, `taylorCoeff_extremalHarmonicH`,
  `extremalHarmonic_boundaryDist_eq_beta`: extremal mapping $f_\beta \in
  \tilde{G}^0_{\mathcal{H}}(\beta)$ and $d(f_\beta(0), \partial f_\beta(\mathbb{D})) = \beta$
  for $\frac{1}{3} \le \beta < 1$.
- `harmonic_boundaryDist_gt_beta_of_lt_third`: uniform Koebe covering improvement proving
  $d(f(0), \partial f(\mathbb{D})) \ge \rho(\beta) > \beta$ for $0 \le \beta < 1/3$.
- `harmonicAlluHalderRadius`, `harmonic_allu_halder_bohr_ineq`, `harmonic_allu_halder_sharp`,
  `harmonic_allu_halder_not_sharp_lt_third`: Allu–Halder's theorem,
  sharpness on $[1/3, 1/2)$, and uniform improvement on $(0, 1/3)$.
- `harmonicGenEq`, `harmonicGenRadius`, `harmonic_general_bohr_ineq`,
  `harmonic_cor_3_7_bohr_ineq`, `harmonic_cor_3_7_sharp`, `harmonic_cor_3_8_first`,
  `harmonic_cor_3_8_second`, `harmonic_cor_3_9_first`, `harmonic_cor_3_9_second`,
  `corollary_3_9_not_sharp_lt_half`: Theorem 3.5 and Corollaries 3.1–3.3
  (see `HarmonicBohrSharpness` for the inactive-$n = 1$ extension and full sharpness/non-sharpness
  companions).

## Source correspondence

- `main.tex`: Section 3 (Theorem 3.4 `\label{B-theorem-3.1}`,
  Theorem 3.5 `\label{B-thm-3.1}`, and Corollaries 3.1–3.3, lines 553–648, 735–785).

## Formalization notes

- **Koebe covering gap for $0 \le \beta < 1/3$**: every $f \in \tilde{G}^0_{\mathcal{H}}(\beta)$
  covers a disc of radius $\rho(\beta) > \beta$ (`harmonic_boundaryDist_gt_beta_of_lt_third`), so
  radii obtained by equating the majorant to $\beta$ are strictly improvable when $0 < \beta < 1/3$
  (`harmonic_allu_halder_not_sharp_lt_third`, and see `HarmonicBohrSharpness`), while sharp for
  $\frac{1}{3} \le \beta < 1$ (`extremalHarmonic_boundaryDist_eq_beta`).
- **Fixed $n = 1$ normalization $|a_1| + |b_1| = 1$**: whenever $0 < \beta < 1/2$ and $n = 1$
  contributes to $S^f_{\mu,\lambda,m,N}(r)$ ($N = 1$, $N = 2$ with $\lambda > 0$, or $N \ge 3$ with
  $\mu > 0$), replacing $|a_1| + |b_1| = 1$ by $2(1 - \beta) > 1$ leaves uniform positive slack
  (`corollary_3_9_not_sharp_lt_half`, and see `HarmonicBohrSharpness`); `main.tex:616` omits `≤`
  and `main.tex:638, 645` print $r^N$ for $r^1$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Subclass Monotonicity, Extremal Mapping $f_\beta$, and Koebe Gap for $\beta < 1/3$ -/

section ExtremalAndKoebe

/-- Subclass monotonicity: if $\beta_1 \le \beta_2$, then
$\tilde{G}^0_{\mathcal{H}}(\beta_2) \subseteq \tilde{G}^0_{\mathcal{H}}(\beta_1)$
(in particular $\tilde{G}^0_{\mathcal{H}}(\beta) \subseteq \tilde{G}^0_{\mathcal{H}}(0)$ for
$0 \le \beta < 1$, `main.tex:574`). -/
theorem InClassGtilde0.of_le {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {h g : ℂ → ℂ}
    (hf : InClassGtilde0 β₂ h g) : InClassGtilde0 β₁ h g := by
  rw [inClassGtilde0_iff] at hf ⊢
  refine ⟨hf.1, lt_of_le_of_lt hβ hf.2.1, fun z hz ↦ ?_⟩
  linarith [hf.2.2 z hz]

/-- Extremal analytic-harmonic map $f_\beta(z) = z \bigl(\beta + (1 - \beta)\frac{1+z}{1-z}\bigr)$
from `\eqref{Eq-3.10}` (`main.tex:774`). -/
noncomputable def extremalHarmonicH (β : ℝ) (z : ℂ) : ℂ :=
  z * ((β : ℂ) + ((1 - β : ℝ) : ℂ) * ((1 + z) / (1 - z)))

theorem extremalHarmonicH_def (β : ℝ) (z : ℂ) :
    extremalHarmonicH β z = z * ((β : ℂ) + ((1 - β : ℝ) : ℂ) * ((1 + z) / (1 - z))) := by
  rw [extremalHarmonicH]

@[simp, grind =]
theorem extremalHarmonicH_apply (β : ℝ) (z : ℂ) :
    extremalHarmonicH β z = z * ((β : ℂ) + ((1 - β : ℝ) : ℂ) * ((1 + z) / (1 - z))) := by
  rw [extremalHarmonicH]

/-- Power-series expansion of `extremalHarmonicH β` on the open unit disc:
$f_\beta(z) = z + \sum_{n=2}^\infty 2(1 - \beta) z^n$. -/
theorem hasSum_extremalHarmonicH (β : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then (0 : ℂ) else if n = 1 then 1 else ((2 * (1 - β) : ℝ) : ℂ)) * z ^ n)
      (extremalHarmonicH β z) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hzn; exact lt_irrefl 1 hzn
  have hgeo := (hasSum_geometric_of_norm_lt_one hzn).mul_left (((2 * (1 - β) : ℝ) : ℂ) * z ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, zero_mul,
    zero_add, one_ne_zero, pow_one, one_mul]
  refine hgeo.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
  · simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show k + 2 ≠ 1 by omega, pow_add]
    ring
  · congr 1
    refine mul_right_cancel₀ h1z ?_
    rw [mul_assoc, inv_mul_cancel₀ h1z, mul_one, extremalHarmonicH_apply, sub_mul, mul_assoc,
      add_mul, mul_assoc ((1 - β : ℝ) : ℂ), div_mul_cancel₀ _ h1z]
    push_cast
    ring

/-- Exact Taylor coefficients of `extremalHarmonicH β`:
$a_0 = 0$, $a_1 = 1$, and $a_n = 2(1 - \beta)$ for $n \ge 2$. -/
theorem taylorCoeff_extremalHarmonicH (β : ℝ) (n : ℕ) :
    Complex.taylorCoeffAtZero (extremalHarmonicH β) n =
      if n = 0 then 0 else if n = 1 then 1 else ((2 * (1 - β) : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else if k = 1 then 1 else ((2 * (1 - β) : ℝ) : ℂ)
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    refine (hasSum_extremalHarmonicH β hw).summable.norm.congr fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]
    simp [c]
  have hev : extremalHarmonicH β =ᶠ[𝓝 (0 : ℂ)]
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) c :=
    Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hasSum_extremalHarmonicH β hw).tsum_eq.symm
  rw [Complex.taylorCoeffAtZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad n, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- For every $\beta < 1$, $(f_\beta, 0) \in \tilde{G}^0_{\mathcal{H}}(\beta)$. -/
theorem extremalHarmonicH_inClassGtilde0 {β : ℝ} (hβ : β < 1) :
    InClassGtilde0 β (extremalHarmonicH β) 0 := by
  have hh_diff : DifferentiableOn ℂ (extremalHarmonicH β) (ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hzn; exact lt_irrefl 1 hzn
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold extremalHarmonicH
    fun_prop (disch := exact h1z)
  have hh0 : extremalHarmonicH β 0 = 0 := by simp
  have hh1 : deriv (extremalHarmonicH β) 0 = 1 := by
    simpa [Complex.taylorCoeffAtZero_one] using taylorCoeff_extremalHarmonicH β 1
  rw [inClassGtilde0_iff, inClassH0_iff, inClassH_iff, isHarmonicOnDisc_iff]
  refine ⟨⟨⟨⟨hh_diff, differentiableOn_const 0, rfl⟩, hh0, hh1⟩, deriv_const 0 (0 : ℂ)⟩,
    hβ, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.1
  have hz0 : z ≠ 0 := hz.2
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hzn; exact lt_irrefl 1 hzn
  simp only [Pi.zero_apply, zero_div, norm_zero, extremalHarmonicH_apply,
    mul_div_cancel_left₀ _ hz0, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left,
    Complex.re_ofReal_mul]
  have hre_cayley : 0 < ((1 + z) / (1 - z)).re := by
    have h1z_sq : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
    rw [Complex.div_re]
    have hnum : (1 + z).re * (1 - z).re / Complex.normSq (1 - z) +
          (1 + z).im * (1 - z).im / Complex.normSq (1 - z) =
        (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
      rw [← add_div]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im, zero_add, zero_sub]
      ring
    rw [hnum]
    exact div_pos (by nlinarith [norm_nonneg z]) h1z_sq
  exact mul_pos (sub_pos.mpr hβ) hre_cayley

/-- Exact value of $|f_\beta(r)|$ on the positive real radius $r \in [0, 1)$. -/
theorem norm_extremalHarmonic_pos_real {β r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖harmEval (extremalHarmonicH β) 0 (r : ℂ)‖ =
      r * (β + (1 - β) * ((1 + r) / (1 - r))) := by
  have heq : harmEval (extremalHarmonicH β) 0 (r : ℂ) =
      ((r * (β + (1 - β) * ((1 + r) / (1 - r))) : ℝ) : ℂ) := by
    simp [harmEval_apply, extremalHarmonicH_apply]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hβ_sub : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  rw [heq, Complex.norm_of_nonneg (by positivity)]

/-- For $\frac{1}{3} \le \beta < 1$, `extremalHarmonicH β` omits $-\beta$ on $\mathbb{D}$ and its
image has Euclidean boundary distance $d(f_\beta(0), \partial f_\beta(\mathbb{D})) = \beta$. -/
theorem extremalHarmonic_boundaryDist_eq_beta {β : ℝ} (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1) :
    (-(β : ℂ) ∉ harmEval (extremalHarmonicH β) 0 '' ball (0 : ℂ) 1) ∧
      (harmEval (extremalHarmonicH β) 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval (extremalHarmonicH β) 0 '' ball (0 : ℂ) 1)
        (harmEval (extremalHarmonicH β) 0 0) = β := by
  have hβ0 : 0 ≤ β := by linarith
  let U : Set ℂ := harmEval (extremalHarmonicH β) 0 '' ball (0 : ℂ) 1
  have homit : -(β : ℂ) ∉ U := by
    rintro ⟨z, hz, hfz⟩
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hzn; exact lt_irrefl 1 hzn
    rw [harmEval_apply, Pi.zero_apply, star_zero, add_zero, extremalHarmonicH_apply] at hfz
    have hfac : (z + 1) * (((1 - 2 * β : ℝ) : ℂ) * z + (β : ℂ)) = 0 := by
      have hmul := congrArg (fun w : ℂ ↦ w * (1 - z)) hfz
      have hsimp : z * ((β : ℂ) + ((1 - β : ℝ) : ℂ) * ((1 + z) / (1 - z))) * (1 - z) =
          z * ((β : ℂ) * (1 - z) + ((1 - β : ℝ) : ℂ) * (1 + z)) := by
        field_simp [h1z]
      rw [hsimp] at hmul
      calc (z + 1) * (((1 - 2 * β : ℝ) : ℂ) * z + (β : ℂ))
          = z * ((β : ℂ) * (1 - z) + ((1 - β : ℝ) : ℂ) * (1 + z)) - (-(β : ℂ) * (1 - z)) := by
            push_cast; ring
        _ = 0 := sub_eq_zero.mpr hmul
    rcases mul_eq_zero.mp hfac with hz_neg1 | hlin
    · have hz_eq : z = -1 := eq_neg_iff_add_eq_zero.mpr hz_neg1
      rw [hz_eq, norm_neg, norm_one] at hzn
      exact lt_irrefl 1 hzn
    · have hlin' : ((1 - 2 * β : ℝ) : ℂ) * z = -(β : ℂ) := eq_neg_iff_add_eq_zero.mpr hlin
      have hnorm := congrArg norm hlin'
      rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hβ0] at hnorm
      by_cases h12 : 0 ≤ 1 - 2 * β
      · rw [abs_of_nonneg h12] at hnorm
        nlinarith [norm_nonneg z]
      · push Not at h12
        rw [abs_of_neg h12] at hnorm
        nlinarith [norm_nonneg z]
  have hnc : Uᶜ.Nonempty := ⟨-(β : ℂ), homit⟩
  refine ⟨homit, hnc, le_antisymm ?_ ?_⟩
  · have h0 : harmEval (extremalHarmonicH β) 0 0 = 0 := by simp [harmEval_apply]
    rw [h0, boundaryDist_def]
    have hclos : -(β : ℂ) ∈ closure U := by
      rw [mem_closure_iff_nhds]
      intro V hV
      let γ : ℝ → ℂ := fun r ↦ -((r * (β + (1 - β) * ((1 - r) / (1 + r))) : ℝ) : ℂ)
      have hγ_cont : ContinuousAt γ 1 := by dsimp [γ]; fun_prop (disch := norm_num)
      have hγ_one : γ 1 = -(β : ℂ) := by simp [γ]
      have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), γ r ∈ V :=
        (hγ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (hγ_one ▸ hV)
      obtain ⟨r, hrV, hr_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
      refine ⟨γ r, hrV, -(r : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr_mem.1.le]
        exact hr_mem.2
      · rw [harmEval_apply, Pi.zero_apply, star_zero, add_zero, extremalHarmonicH_apply]
        dsimp only [γ]
        push_cast
        rw [sub_neg_eq_add, ← sub_eq_add_neg]
        ring
    have hfront : -(β : ℂ) ∈ frontier U := ⟨hclos, fun hint ↦ homit (interior_subset hint)⟩
    calc Metric.infDist 0 (frontier U)
        ≤ dist 0 (-(β : ℂ)) := Metric.infDist_le_dist_of_mem hfront
      _ = β := by rw [dist_zero_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ0]
  · exact beta_le_boundaryDist hβ0 (extremalHarmonicH_inClassGtilde0 hβ1) hnc

/-- **Uniform Koebe covering improvement for $0 \le \beta < 1/3$**:
there exists $\rho > \beta$ (at $r_0 = \frac{1-\beta}{2(1-2\beta)} \in (0,1)$)
such that every $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$ covers `ball 0 ρ`, and
hence satisfies $d(f(0), \partial f(\mathbb{D})) \ge \rho > \beta$ whenever
$f(\mathbb{D}) \neq \mathbb{C}$. -/
theorem harmonic_boundaryDist_gt_beta_of_lt_third {β : ℝ} (hβ0 : 0 ≤ β) (hβ_lt : β < 1 / 3) :
    ∃ ρ > β, ∀ h g : ℂ → ℂ, InClassGtilde0 β h g →
      ball (0 : ℂ) ρ ⊆ harmEval h g '' ball (0 : ℂ) 1 ∧
        ((harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
          ρ ≤ boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0)) := by
  let r : ℝ := (1 - β) / (2 * (1 - 2 * β))
  have h1β : 0 < 1 - β := by linarith
  have h12 : 0 < 1 - 2 * β := by linarith
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  let ρ : ℝ := r * (β + (1 - β) * ((1 - r) / (1 + r)))
  have hρ_gt : β < ρ := by
    have h1r : 0 < 1 + r := by linarith
    have hid : ρ - β = (1 - r) * ((1 - 2 * β) * r - β) / (1 + r) := by
      dsimp [ρ]; field_simp [h1r.ne']; ring
    have hmid : (1 - 2 * β) * r - β = (1 - 3 * β) / 2 := by
      dsimp [r]; field_simp [h12.ne']; ring
    rw [← sub_pos, hid, hmid]
    exact div_pos (mul_pos (by linarith) (by linarith)) h1r
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hβ0 hρ_gt
  refine ⟨ρ, hρ_gt, fun h g hf ↦ ?_⟩
  have hf_sp := inClassGtilde0_iff.mp hf
  have hh_in := (inClassH_iff.mp (inClassH0_iff.mp hf_sp.1).1).1
  have hh_diff := (isHarmonicOnDisc_iff.mp hh_in).1
  have hg_diff := (isHarmonicOnDisc_iff.mp hh_in).2.1
  have hg0 := (isHarmonicOnDisc_iff.mp hh_in).2.2
  have hh0 := (inClassH_iff.mp (inClassH0_iff.mp hf_sp.1).1).2.1
  have hsub : ball (0 : ℂ) ρ ⊆ harmEval h g '' ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    by_contra hw_not
    have hc1_ball : ContDiffOn ℝ 1 (harmEval h g) (ball (0 : ℂ) 1) := by
      have hh_c1 : ContDiffOn ℝ 1 h (ball (0 : ℂ) 1) :=
        ((hh_diff.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top
      have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1) :=
        ((hg_diff.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top
      have hconj_c1 : ContDiffOn ℝ 1 (fun z ↦ star (g z)) (ball (0 : ℂ) 1) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hg_c1
      have hfun : harmEval h g = fun z ↦ h z + star (g z) :=
        funext fun z ↦ harmEval_apply h g z
      rw [hfun]; exact hh_c1.add hconj_c1
    have hc1_cb : ContDiffOn ℝ 1 (harmEval h g) (closedBall (0 : ℂ) r) :=
      hc1_ball.mono (closedBall_subset_ball hr1)
    have havoid_cb : ∀ z ∈ closedBall (0 : ℂ) r, harmEval h g z ≠ w := fun z hz hzw ↦
      hw_not ⟨z, closedBall_subset_ball hr1 hz, hzw⟩
    have hwind0 : TauCeti.Contour.windingNumber (harmEval h g ∘ circleMap 0 r) 0
        (2 * Real.pi) w = 0 := by
      simpa only [zero_add] using TauCeti.Contour.windingNumber_comp_circleMap_eq_zero hr0.le
        hc1_cb havoid_cb 0
    let H : ℝ → ℝ → ℂ := fun s θ ↦
      ((1 - s : ℝ) : ℂ) * harmEval h g (circleMap 0 r θ) +
        (s : ℂ) * (((ρ / r : ℝ) : ℂ) * circleMap 0 r θ)
    have hmaps_cb : ∀ θ : ℝ, circleMap 0 r θ ∈ closedBall (0 : ℂ) r := fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    have hmaps_ball : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦
      closedBall_subset_ball hr1 (hmaps_cb θ)
    have hH_cont : ContinuousOn (Function.uncurry H)
        (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) := by
      have hharm_cont : ContinuousOn (fun p : ℝ × ℝ ↦ harmEval h g (circleMap 0 r p.2))
          (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) :=
        hc1_cb.continuousOn.comp ((continuous_circleMap 0 r).comp continuous_snd).continuousOn
          fun p _ ↦ hmaps_cb p.2
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ))
          (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) := by fun_prop
      have hc2 : ContinuousOn
          (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (((ρ / r : ℝ) : ℂ) * circleMap 0 r p.2))
          (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) :=
        (Continuous.mul (Complex.continuous_ofReal.comp continuous_fst)
          (continuous_const.mul ((continuous_circleMap 0 r).comp continuous_snd))).continuousOn
      exact (hc1.mul hharm_cont).add hc2
    have hH_pw : ∀ s ∈ Icc (0 : ℝ) 1, TauCeti.IsPiecewiseC1On (H s) 0 (2 * Real.pi) := by
      intro s _
      refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
      have hc_harm : ContDiffOn ℝ 1 (fun θ ↦ harmEval h g (circleMap 0 r θ))
          (uIcc 0 (2 * Real.pi)) :=
        hc1_cb.comp (contDiff_circleMap 0 r).contDiffOn fun θ _ ↦ hmaps_cb θ
      have hc_circ : ContDiffOn ℝ 1 (fun θ ↦ ((ρ / r : ℝ) : ℂ) * circleMap 0 r θ)
          (uIcc 0 (2 * Real.pi)) :=
        contDiffOn_const.mul ((contDiff_circleMap 0 r).contDiffOn.of_le le_top)
      exact (contDiffOn_const.mul hc_harm).add (contDiffOn_const.mul hc_circ)
    have hH_closed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi) := fun s _ ↦ by
      have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
        simpa using periodic_circleMap 0 r 0
      simp [H, hper]
    have hH_avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ uIcc 0 (2 * Real.pi), H s θ ≠ w := by
      intro s hs θ _
      set z : ℂ := circleMap 0 r θ
      have hz_norm : ‖z‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hre_ge : ρ / r ≤ (harmEval h g z / z).re := by
        have hρr : ρ / r = β + (1 - β) * ((1 - r) / (1 + r)) := by
          dsimp [ρ]; field_simp [hr0.ne']
        rw [hρr]
        let u : ℂ := g z / z
        let ε : ℂ := if u = 0 then 1 else (‖u‖ : ℂ) / u
        have hε : ‖ε‖ = 1 := by
          dsimp [ε]; split_ifs with hu
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
              div_self (norm_ne_zero_iff.mpr hu)]
        let P : ℂ → ℂ := fun ζ ↦
          (dslope h 0 ζ - (β : ℂ) - ε * dslope g 0 ζ) / ((1 - β : ℝ) : ℂ)
        have hβ1 : 0 < 1 - β := by linarith
        have hP_cara : Complex.IsCaratheodoryOnDisc P := by
          rw [Complex.isCaratheodoryOnDisc_iff]
          have hdh := (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hh_diff
          have hdg := (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hg_diff
          refine ⟨((hdh.sub (differentiableOn_const _)).sub (hdg.const_mul ε)).div_const _,
            fun ζ hζ ↦ ?_⟩
          by_cases hζ0 : ζ = 0
          · subst hζ0
            have hh1 := (inClassH_iff.mp (inClassH0_iff.mp hf_sp.1).1).2.2
            have hg1 := (inClassH0_iff.mp hf_sp.1).2
            dsimp [P]; rw [dslope_same, dslope_same, hh1, hg1, mul_zero, sub_zero,
              ← Complex.ofReal_one, ← Complex.ofReal_sub,
              div_self (Complex.ofReal_ne_zero.mpr hβ1.ne')]
            simp
          · dsimp [P]
            rw [dslope_of_ne _ hζ0, dslope_of_ne _ hζ0, slope_def_module, slope_def_module,
              hh0, hg0]
            simp only [sub_zero, smul_eq_mul, ← div_eq_inv_mul, Complex.div_ofReal_re]
            refine div_nonneg ?_ hβ1.le
            simp only [Complex.sub_re, Complex.ofReal_re]
            have hle : (ε * (g ζ / ζ)).re ≤ ‖g ζ / ζ‖ :=
              (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hε, one_mul])
            linarith [hf_sp.2.2 ζ ⟨hζ, hζ0⟩]
        have hP0_re : (P 0).re = 1 := by
          have hh1 := (inClassH_iff.mp (inClassH0_iff.mp hf_sp.1).1).2.2
          have hg1 := (inClassH0_iff.mp hf_sp.1).2
          dsimp [P]; rw [dslope_same, dslope_same, hh1, hg1, mul_zero, sub_zero,
            ← Complex.ofReal_one, ← Complex.ofReal_sub,
            div_self (Complex.ofReal_ne_zero.mpr hβ1.ne')]
          simp
        have hclow := hP_cara.re_zero_mul_one_sub_div_one_add_le_re (hmaps_ball θ)
        rw [hP0_re, one_mul, hz_norm] at hclow
        have hPz_re : (P z).re = ((h z / z).re - β - ‖u‖) / (1 - β) := by
          dsimp [P]
          rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_module, slope_def_module, hh0, hg0]
          simp only [sub_zero, smul_eq_mul, ← div_eq_inv_mul, Complex.div_ofReal_re,
            Complex.sub_re, Complex.ofReal_re]
          have hεu : (ε * u).re = ‖u‖ := by
            dsimp [ε]; split_ifs with hu
            · simp [hu]
            · rw [div_mul_cancel₀ _ hu, Complex.ofReal_re]
          exact congrArg (fun x ↦ ((h z / z).re - β - x) / (1 - β)) hεu
        rw [hPz_re, le_div_iff₀ hβ1] at hclow
        have hconj_ge : -‖u‖ ≤ (star (g z) / z).re := by
          have h1 := Complex.re_le_norm (-(star (g z) / z))
          rw [Complex.neg_re, norm_neg, norm_div, norm_star, ← norm_div] at h1
          linarith
        have hharm_re : (harmEval h g z / z).re = (h z / z).re + (star (g z) / z).re := by
          rw [harmEval_apply, add_div, Complex.add_re]
        linarith
      have hH_div : H s θ / z = ((1 - s : ℝ) : ℂ) * (harmEval h g z / z) +
          (s : ℂ) * ((ρ / r : ℝ) : ℂ) := by
        change (((1 - s : ℝ) : ℂ) * harmEval h g z + (s : ℂ) * (((ρ / r : ℝ) : ℂ) * z)) / z =
          ((1 - s : ℝ) : ℂ) * (harmEval h g z / z) + (s : ℂ) * ((ρ / r : ℝ) : ℂ)
        field_simp [hz0]
      have hH_re : ρ / r ≤ (H s θ / z).re := by
        rw [hH_div, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        nlinarith [hs.1, hs.2]
      have hnorm_H : ‖w‖ < ‖H s θ‖ := by
        have h1 : ρ / r ≤ ‖H s θ‖ / r :=
          hH_re.trans ((Complex.re_le_norm _).trans_eq (by rw [norm_div, hz_norm]))
        rw [div_le_div_iff_of_pos_right hr0] at h1
        linarith
      exact fun hEq ↦ hnorm_H.ne (by rw [hEq])
    have hwind_eq : TauCeti.Contour.windingNumber (harmEval h g ∘ circleMap 0 r) 0
          (2 * Real.pi) w =
        TauCeti.Contour.windingNumber (circleMap 0 ρ) 0 (2 * Real.pi) w := by
      have heq := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc
        hH_cont hH_pw hH_closed hH_avoid (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one)
      have hH0 : H 0 = harmEval h g ∘ circleMap 0 r := by
        ext θ; simp [H]
      have hH1 : H 1 = circleMap 0 ρ := by
        ext θ; simp only [H, sub_self, Complex.ofReal_zero, zero_mul, zero_add,
          Complex.ofReal_one, one_mul, circleMap, zero_add]
        push_cast; field_simp [hr0.ne']
      rwa [hH0, hH1] at heq
    have hw_dist : dist w 0 < ρ := by rwa [dist_zero_right]
    have hwind1 : TauCeti.Contour.windingNumber (circleMap 0 ρ) 0 (2 * Real.pi) w = 1 :=
      TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hw_dist
    rw [hwind0, hwind1] at hwind_eq
    exact zero_ne_one hwind_eq
  refine ⟨hsub, fun hnc ↦ ?_⟩
  have h0 : harmEval h g 0 = 0 := by simp [harmEval_apply, hh0, hg0]
  rw [h0, boundaryDist_def]
  let U : Set ℂ := harmEval h g '' ball (0 : ℂ) 1
  have hU_ne : U.Nonempty := ⟨harmEval h g 0, 0, mem_ball_self one_pos, rfl⟩
  have hfront_ne : (frontier U).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, frontier_eq_empty_iff]
    rintro (h_empty | h_univ)
    · exact hU_ne.ne_empty h_empty
    · exact hnc.ne_empty (by rw [← Set.compl_univ, ← h_univ])
  have hsub_int : ball (0 : ℂ) ρ ⊆ interior U := interior_maximal hsub isOpen_ball
  refine (Metric.le_infDist hfront_ne).mpr fun y hy ↦ ?_
  have hy_not : y ∉ ball (0 : ℂ) ρ := fun hyb ↦ hy.2 (hsub_int hyb)
  simpa [Metric.mem_ball, dist_comm] using hy_not

end ExtremalAndKoebe

/-! ### Allu–Halder's Harmonic Bohr Theorem -/

section AlluHalderTheorem

/-- Closed-form Bohr radius
$r_f(\beta) = \frac{-1 - \beta + \sqrt{1 + 6\beta - 7\beta^2}}{2(1 - 2\beta)}$
from `\label{B-theorem-3.1}` (`main.tex:587`). -/
noncomputable def harmonicAlluHalderRadius (β : ℝ) : ℝ :=
  (-1 - β + Real.sqrt (1 + 6 * β - 7 * β ^ 2)) / (2 * (1 - 2 * β))

theorem harmonicAlluHalderRadius_def (β : ℝ) :
    harmonicAlluHalderRadius β =
      (-1 - β + Real.sqrt (1 + 6 * β - 7 * β ^ 2)) / (2 * (1 - 2 * β)) := by
  rw [harmonicAlluHalderRadius]

/-- For $0 < \beta < 1/2$, `harmonicAlluHalderRadius β` is the unique root in $(0, 1)$ of
$(1 - 2\beta) r^2 + (1 + \beta) r - \beta = 0$. -/
theorem harmonicAlluHalderRadius_spec {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    harmonicAlluHalderRadius β ∈ Ioo (0 : ℝ) 1 ∧
      (1 - 2 * β) * harmonicAlluHalderRadius β ^ 2 +
        (1 + β) * harmonicAlluHalderRadius β - β = 0 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1, (1 - 2 * β) * y ^ 2 + (1 + β) * y - β = 0 →
        y = harmonicAlluHalderRadius β := by
  have h12 : 0 < 1 - 2 * β := by linarith
  have hdisc : 0 < 1 + 6 * β - 7 * β ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 + 6 * β - 7 * β ^ 2) ^ 2 = 1 + 6 * β - 7 * β ^ 2 :=
    Real.sq_sqrt hdisc.le
  set r₀ := harmonicAlluHalderRadius β
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]; rw [harmonicAlluHalderRadius_def, div_pos_iff_of_pos_right (by positivity)]
    have hgt : 1 + β < Real.sqrt (1 + 6 * β - 7 * β ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + β)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  have hr₀_lt1 : r₀ < 1 := by
    dsimp [r₀]; rw [harmonicAlluHalderRadius_def, div_lt_one (by positivity)]
    have hlt : Real.sqrt (1 + 6 * β - 7 * β ^ 2) < 3 - 3 * β := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 - 3 * β)]
      exact Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
    linarith
  have hquad : (1 - 2 * β) * r₀ ^ 2 + (1 + β) * r₀ - β = 0 := by
    set s := Real.sqrt (1 + 6 * β - 7 * β ^ 2)
    have hr0_eq : r₀ = (-1 - β + s) / (2 * (1 - 2 * β)) := harmonicAlluHalderRadius_def β
    have hs2 : s ^ 2 = 1 + 6 * β - 7 * β ^ 2 := hsq
    rw [hr0_eq]
    field_simp [h12.ne']
    linear_combination hs2
  refine ⟨⟨hr₀_pos, hr₀_lt1⟩, hquad, fun y hy hqy ↦ ?_⟩
  have hdiff : (y - r₀) * ((1 - 2 * β) * (y + r₀) + (1 + β)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hEq | hpos
  · exact sub_eq_zero.mp hEq
  · exfalso; nlinarith [hy.1]

private lemma harmonic_tail_tsum_le_two {β r : ℝ} (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) :
    (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (k + 2)‖) * r ^ (k + 2)) ≤
      2 * (1 - β) * r ^ 2 / (1 - r) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
  have hcoeff : ∀ k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (k + 2)‖) * r ^ (k + 2) ≤
      (2 * (1 - β) * r ^ 2) * r ^ k := fun k ↦ by
    have hc := harmonic_coeff_sum_le hf (n := k + 2) (by omega)
    have hp : r ^ (k + 2) = r ^ 2 * r ^ k := by rw [← pow_add, add_comm]
    rw [hp]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * (1 - β) * r ^ 2)
  refine (Finset.sum_le_sum fun k _ ↦ hcoeff k).trans ?_
  refine (hs.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **Allu–Halder's harmonic Bohr inequality** (`\label{B-theorem-3.1}`, `main.tex:586–588`):
for $0 < \beta < 1/2$, $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$ with
$f(\mathbb{D}) \neq \mathbb{C}$, and $|z| = r \le r_f(\beta)$,
$|z| + \sum_{n=2}^\infty (|a_n| + |b_n|) |z|^n \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem harmonic_allu_halder_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r) (hr : r ≤ harmonicAlluHalderRadius β) :
    r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (k + 2)‖) * r ^ (k + 2)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨hr_f_mem, hr_f_eq, _⟩ := harmonicAlluHalderRadius_spec hβ0 hβ_half
  have hr0 : 0 ≤ r := hzr ▸ norm_nonneg z
  have hr1 : r < 1 := lt_of_le_of_lt hr hr_f_mem.2
  have htsum_le := harmonic_tail_tsum_le_two (by linarith) hr0 hr1 hf
  have hquad_le : (1 - 2 * β) * r ^ 2 + (1 + β) * r - β ≤ 0 := by
    have hr2 : r ^ 2 ≤ harmonicAlluHalderRadius β ^ 2 := pow_le_pow_left₀ hr0 hr 2
    nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hle_beta : r + 2 * (1 - β) * r ^ 2 / (1 - r) ≤ β := by
    have hid : β - (r + 2 * (1 - β) * r ^ 2 / (1 - r)) =
        -((1 - 2 * β) * r ^ 2 + (1 + β) * r - β) / (1 - r) := by
      field_simp [h1r.ne']; ring
    have hnn : 0 ≤ -((1 - 2 * β) * r ^ 2 + (1 + β) * r - β) / (1 - r) :=
      div_nonneg (by linarith) h1r.le
    linarith
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  linarith

/-- **Sharpness of `harmonicAlluHalderRadius β` for $\frac{1}{3} \le \beta < \frac{1}{2}$**: for
every $r \in (r_f(\beta), 1)$, `extremalHarmonicH β` violates
`\eqref{B-eqq-3.2}` at radius $r$. -/
theorem harmonic_allu_halder_sharp {β r : ℝ} (hβ_ge : 1 / 3 ≤ β) (hβ_half : β < 1 / 2)
    (hr_gt : harmonicAlluHalderRadius β < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
        r + ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * r ^ (k + 2) := by
  intro h
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  obtain ⟨hr_f_mem, hr_f_eq, _⟩ := harmonicAlluHalderRadius_spec hβ0 hβ_half
  obtain ⟨_, hnc, hbd_eq⟩ := extremalHarmonic_boundaryDist_eq_beta hβ_ge hβ1
  have hr0 : 0 < r := lt_trans hr_f_mem.1 hr_gt
  refine ⟨extremalHarmonicH_inClassGtilde0 hβ1, hnc, ?_⟩
  rw [hbd_eq]
  have htsum_eq : (∑' k : ℕ,
        (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * r ^ (k + 2)) =
      2 * (1 - β) * r ^ 2 / (1 - r) := by
    have hc : (fun k : ℕ ↦
        (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2)‖) * r ^ (k + 2)) =
        fun k ↦ (2 * (1 - β) * r ^ 2) * r ^ k := by
      ext k
      have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (k + 2) = 0 :=
        (Complex.taylorCoeffAtZero_const 0 (k + 2)).trans (ite_self _)
      rw [taylorCoeff_extremalHarmonicH, ite_eq_right (by omega), ite_eq_right (by omega),
        h0, norm_zero, add_zero,
        Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * (1 - β)),
        show r ^ (k + 2) = r ^ 2 * r ^ k by rw [← pow_add, add_comm]]
      ring
    rw [hc, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
  rw [htsum_eq]
  have hquad_pos : 0 < (1 - 2 * β) * r ^ 2 + (1 + β) * r - β := by
    have hr2 : harmonicAlluHalderRadius β ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hr_gt hr_f_mem.1.le two_ne_zero
    nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : r + 2 * (1 - β) * r ^ 2 / (1 - r) - β =
      ((1 - 2 * β) * r ^ 2 + (1 + β) * r - β) / (1 - r) := by
    field_simp [h1r.ne']; ring
  have hpos : 0 < ((1 - 2 * β) * r ^ 2 + (1 + β) * r - β) / (1 - r) := div_pos hquad_pos h1r
  linarith

/-- **Non-sharpness of `harmonicAlluHalderRadius β` for $0 < \beta < 1/3$**:
because every non-surjective $f \in \tilde{G}^0_{\mathcal{H}}(\beta)$ satisfies
$d(f(0), \partial f(\mathbb{D})) \ge \rho(\beta) > \beta$, there exists $R' \in (r_f(\beta), 1)$
such that `\eqref{B-eqq-3.2}` holds up to $R'$ across $\tilde{G}^0_{\mathcal{H}}(\beta)$. -/
theorem harmonic_allu_halder_not_sharp_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < 1 / 3) :
    ∃ R' ∈ Ioo (harmonicAlluHalderRadius β) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R',
          r + (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (k + 2)‖ +
              ‖Complex.taylorCoeffAtZero g (k + 2)‖) * r ^ (k + 2)) ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨ρ, hρ_gt, hkoebe⟩ := harmonic_boundaryDist_gt_beta_of_lt_third hβ0.le hβ_lt
  obtain ⟨hr_f_mem, hr_f_eq, _⟩ := harmonicAlluHalderRadius_spec hβ0 (by linarith)
  set r_f := harmonicAlluHalderRadius β
  let M : ℝ → ℝ := fun r ↦ r + 2 * (1 - β) * r ^ 2 / (1 - r)
  have hM_rf : M r_f = β := by
    have h1rf : 1 - r_f ≠ 0 := by linarith [hr_f_mem.2]
    dsimp [M]; field_simp [h1rf]; linarith
  have hM_cont : ContinuousAt M r_f := by
    dsimp [M]; fun_prop (disch := linarith [hr_f_mem.2])
  have hev : ∀ᶠ r in 𝓝[>] r_f, M r < ρ :=
    (hM_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hM_rf ▸ hρ_gt))
  obtain ⟨R', hMR', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hr_f_mem.2)).exists
  refine ⟨R', hR'_mem, fun h g hf hnc r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR'_mem.2
  have htsum_le := harmonic_tail_tsum_le_two (by linarith) hr0 hr1 hf
  have hM_mono : M r ≤ M R' := by
    dsimp [M]
    have hr2 : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
    have hdiv : 2 * (1 - β) * r ^ 2 / (1 - r) ≤ 2 * (1 - β) * R' ^ 2 / (1 - R') :=
      div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_left hr2 (by linarith))
        (by linarith [hR'_mem.2]) (by linarith [hr.2])
    linarith [hr.2]
  have hbd := (hkoebe h g hf).2 hnc
  linarith

end AlluHalderTheorem

/-! ### Generalized Harmonic Bohr–Rogosinski Theorem and Corollaries -/

section GeneralHarmonicBohrRogosinski

/-- Defining function $\Phi^{m, N, t}_{\mu, \lambda, \beta}(r)$ for the harmonic Bohr–Rogosinski
radius in `\label{B-thm-3.1}` (`main.tex:599, 752`). -/
noncomputable def harmonicGenEq (μ lam β : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  let t : ℕ := (N - 1) / 2
  (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m +
    2 * (1 - β) * r ^ N / (1 - r) +
    4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) +
    (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) - β

theorem harmonicGenEq_def (μ lam β : ℝ) (m N : ℕ) (r : ℝ) :
    harmonicGenEq μ lam β m N r =
      let t : ℕ := (N - 1) / 2
      (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m +
        2 * (1 - β) * r ^ N / (1 - r) +
        4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) +
        (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) - β := by
  rw [harmonicGenEq]

/-- Strict monotonicity of `harmonicGenEq μ lam β m N` on $[0, 1)$ when
$\mu, \lambda \ge 0$, $0 \le \beta < 1$, and $N \ge 1$ (`main.tex:753`). -/
theorem harmonicGenEq_strictMonoOn {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {m N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (harmonicGenEq μ lam β m N) (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [harmonicGenEq_def, harmonicGenEq_def]
  dsimp only
  set t : ℕ := (N - 1) / 2
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hx0 : 0 ≤ x := hx.1
  have hterm1 : (β * x + (1 - β) * ((1 + x) / (1 - x)) * x) ^ m ≤
      (β * y + (1 - β) * ((1 + y) / (1 - y)) * y) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have hdiv : (1 + x) / (1 - x) ≤ (1 + y) / (1 - y) := by
      rw [div_le_div_iff₀ h1x h1y]; nlinarith
    have hmul : ((1 + x) / (1 - x)) * x ≤ ((1 + y) / (1 - y)) * y :=
      mul_le_mul hdiv hxy.le hx0 (by positivity)
    nlinarith
  have hterm2 : 2 * (1 - β) * x ^ N / (1 - x) < 2 * (1 - β) * y ^ N / (1 - y) := by
    have hxN : x ^ N < y ^ N := pow_lt_pow_left₀ hxy hx0 (by omega)
    rw [div_lt_div_iff₀ h1x h1y]
    have h1 : (2 * (1 - β) * x ^ N) * (1 - y) ≤ (2 * (1 - β) * x ^ N) * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * (1 - β) * x ^ N) * (1 - x) < (2 * (1 - β) * y ^ N) * (1 - x) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxN (by positivity)) h1x
    linarith
  have hterm3 : 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * x ^ N * (t : ℝ) / (1 - x) ≤
      4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * y ^ N * (t : ℝ) / (1 - y) := by
    have hc : 0 ≤ 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * (t : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by split_ifs <;> norm_num))
        (sq_nonneg _)) (Nat.cast_nonneg t)
    have hxN : x ^ N ≤ y ^ N := pow_le_pow_left₀ hx0 hxy.le N
    have hdiv : x ^ N / (1 - x) ≤ y ^ N / (1 - y) :=
      div_le_div₀ (pow_nonneg hy_pos.le N) hxN h1y (by linarith)
    calc 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * x ^ N * (t : ℝ) / (1 - x)
        = (4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * (t : ℝ)) *
            (x ^ N / (1 - x)) := by ring
      _ ≤ (4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * (t : ℝ)) *
            (y ^ N / (1 - y)) := mul_le_mul_of_nonneg_left hdiv hc
      _ = 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * y ^ N * (t : ℝ) / (1 - y) := by
          ring
  have hterm4 : (1 + x / (1 - x)) * (4 * lam * (1 - β) ^ 2 * x ^ (2 * t + 2) / (1 - x ^ 2)) ≤
      (1 + y / (1 - y)) * (4 * lam * (1 - β) ^ 2 * y ^ (2 * t + 2) / (1 - y ^ 2)) := by
    have h1 : 1 + x / (1 - x) ≤ 1 + y / (1 - y) :=
      add_le_add_right (div_le_div₀ hy_pos.le hxy.le h1y (by linarith)) 1
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx0, hx.2]
    have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hx2_le : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx0 hxy.le 2
    have hpow : x ^ (2 * t + 2) ≤ y ^ (2 * t + 2) := pow_le_pow_left₀ hx0 hxy.le _
    have h2 : 4 * lam * (1 - β) ^ 2 * x ^ (2 * t + 2) / (1 - x ^ 2) ≤
        4 * lam * (1 - β) ^ 2 * y ^ (2 * t + 2) / (1 - y ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))
        h1y2 (by linarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-- Existence and uniqueness of the root $R^{m, N, t}_{\mu, \lambda, \beta} \in (0, 1)$ of
`harmonicGenEq μ lam β m N r = 0` for $0 < \beta < 1$, $\mu, \lambda \ge 0$, $m, N \ge 1$. -/
theorem existsUnique_harmonicGenRadius {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ harmonicGenEq μ lam β m N r = 0 := by
  let r₁ : ℝ := (1 + β) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hcont : ContinuousOn (harmonicGenEq μ lam β m N) (Icc 0 r₁) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr₁_lt1
    have h1x : 1 - x ≠ 0 := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1]
    refine ContinuousAt.continuousWithinAt ?_
    unfold harmonicGenEq
    fun_prop (disch := assumption)
  have h0 : harmonicGenEq μ lam β m N 0 < 0 := by
    rw [harmonicGenEq_def]
    simp only [mul_zero, zero_add, sub_zero, div_one, zero_pow (by omega : m ≠ 0),
      zero_pow (by omega : N ≠ 0), zero_div, add_zero,
      zero_pow (by omega : 2 * ((N - 1) / 2) + 2 ≠ 0)]
    linarith
  have h1 : 0 < harmonicGenEq μ lam β m N r₁ := by
    rw [harmonicGenEq_def]; dsimp only
    set t : ℕ := (N - 1) / 2
    have hbase_gt1 : 1 < β * r₁ + (1 - β) * ((1 + r₁) / (1 - r₁)) * r₁ := by
      have h1r₁ : 1 - r₁ = (1 - β) / 2 := by dsimp [r₁]; ring
      have h1pr₁ : 1 + r₁ = (3 + β) / 2 := by dsimp [r₁]; ring
      have hβ_ne : 1 - β ≠ 0 := by linarith
      have hid : (1 - β) * ((1 + r₁) / (1 - r₁)) * r₁ = (3 + β) * (1 + β) / 2 := by
        rw [h1r₁, h1pr₁]; dsimp [r₁]; field_simp [hβ_ne]
      rw [hid]; nlinarith
    have hpow_gt1 : 1 < (β * r₁ + (1 - β) * ((1 + r₁) / (1 - r₁)) * r₁) ^ m := by
      calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
        _ < (β * r₁ + (1 - β) * ((1 + r₁) / (1 - r₁)) * r₁) ^ m :=
            pow_lt_pow_left₀ hbase_gt1 zero_le_one (by omega)
    have h1r₁_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt1
    have h1r₁2_pos : 0 < 1 - r₁ ^ 2 := by nlinarith
    have hnn2 : 0 ≤ 2 * (1 - β) * r₁ ^ N / (1 - r₁) :=
      div_nonneg (mul_nonneg (by linarith) (pow_nonneg hr₁_pos.le N)) h1r₁_pos.le
    have hnn3 : 0 ≤ 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r₁ ^ N *
        (t : ℝ) / (1 - r₁) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (by split_ifs <;> norm_num)) (sq_nonneg _)) (pow_nonneg hr₁_pos.le N))
        (Nat.cast_nonneg t)) h1r₁_pos.le
    have hnn4 : 0 ≤ (1 + r₁ / (1 - r₁)) *
        (4 * lam * (1 - β) ^ 2 * r₁ ^ (2 * t + 2) / (1 - r₁ ^ 2)) :=
      mul_nonneg (by positivity) (div_nonneg (by positivity) h1r₁2_pos.le)
    linarith
  obtain ⟨r, hr_icc, hFr⟩ := intermediate_value_Icc hr₁_pos.le hcont ⟨h0.le, h1.le⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr_icc.1 fun h ↦ by subst h; linarith
  have hr1 : r < 1 := lt_of_le_of_lt hr_icc.2 hr₁_lt1
  have hsmono := harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) hN
  refine ⟨r, ⟨⟨hr0, hr1⟩, hFr⟩, fun y ⟨hy_mem, hFy⟩ ↦ ?_⟩
  rcases lt_trichotomy y r with hlt | rfl | hgt
  · have := hsmono ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hr0.le, hr1⟩ hlt; linarith
  · rfl
  · have := hsmono ⟨hr0.le, hr1⟩ ⟨hy_mem.1.le, hy_mem.2⟩ hgt; linarith

/-- The harmonic Bohr–Rogosinski radius $R^{m, N, t}_{\mu, \lambda, \beta} \in (0, 1)$
from `\label{B-thm-3.1}`. -/
noncomputable def harmonicGenRadius (μ lam β : ℝ) (m N : ℕ) : ℝ :=
  if h : 0 ≤ μ ∧ 0 ≤ lam ∧ 0 < β ∧ β < 1 ∧ 1 ≤ m ∧ 1 ≤ N then
    (existsUnique_harmonicGenRadius h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose
  else 0

theorem harmonicGenRadius_def (μ lam β : ℝ) (m N : ℕ) :
    harmonicGenRadius μ lam β m N =
      if h : 0 ≤ μ ∧ 0 ≤ lam ∧ 0 < β ∧ β < 1 ∧ 1 ≤ m ∧ 1 ≤ N then
        (existsUnique_harmonicGenRadius h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          h.2.2.2.2.2).choose
      else 0 := by rw [harmonicGenRadius]

theorem harmonicGenRadius_spec {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    harmonicGenRadius μ lam β m N ∈ Ioo (0 : ℝ) 1 ∧
      harmonicGenEq μ lam β m N (harmonicGenRadius μ lam β m N) = 0 := by
  rw [harmonicGenRadius_def, dite_eq_left ⟨hμ, hlam, hβ0, hβ1, hm, hN⟩]
  exact (existsUnique_harmonicGenRadius hμ hlam hβ0 hβ1 hm hN).choose_spec.1

private lemma harmonic_coeff_sum_le_of_ge_one {β : ℝ} (hβ_half : β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - β) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hf_h0 := (inClassGtilde0_iff.mp hf).1
    have hh1 := (inClassH_iff.mp (inClassH0_iff.mp hf_h0).1).2.2
    have hg1 := (inClassH0_iff.mp hf_h0).2
    rw [Complex.taylorCoeffAtZero_one, Complex.taylorCoeffAtZero_one, hh1, hg1, norm_one,
      norm_zero, add_zero]
    linarith
  · exact harmonic_coeff_sum_le hf hn2

private lemma norm_harmEval_pow_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) {z : ℂ} {r : ℝ}
    (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖harmEval h g z‖ ^ m ≤ (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hzr hr1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  have hg_up := (harmonic_growth_bounds hf hz_ball).2
  have hdiv : (1 + ‖z‖) / (1 - ‖z‖) ≤ (1 + r) / (1 - r) :=
    div_le_div₀ (by positivity) (by linarith) h1r (by linarith)
  have hfac_nn : 0 ≤ β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖)) :=
    add_nonneg hβ0 (mul_nonneg h1β.le (div_nonneg (by positivity) (by linarith)))
  have hstep : ‖z‖ * (β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖))) ≤
      r * (β + (1 - β) * ((1 + r) / (1 - r))) :=
    mul_le_mul hzr (add_le_add_right (mul_le_mul_of_nonneg_left hdiv h1β.le) β) hfac_nn hr0
  linarith

/-- **Generalized harmonic Bohr–Rogosinski inequality** (`\label{B-thm-3.1}`, `main.tex:596–601`):
for $0 < \beta \le 1/2$, $\mu, \lambda \ge 0$, $m, N \ge 1$,
$f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$ with $f(\mathbb{D}) \neq \mathbb{C}$,
and $|z| \le r \le R^{m, N, t}_{\mu, \lambda, \beta}$,
$S^f_{\mu, \lambda, m, N}(r, z) \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem harmonic_general_bohr_ineq {μ lam β : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius μ lam β m N) :
    harmonicBohrS h g μ lam m N r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec hμ hlam hβ0 hβ1 hm hN
  have hr1 : r < 1 := lt_of_le_of_lt hr hR_mem.2
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [harmonicBohrS_def]; dsimp only
  set t : ℕ := (N - 1) / 2
  have hb1 := norm_harmEval_pow_le hβ0.le hβ1 m hf hzr hr0 hr1
  have hb2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
        ‖Complex.taylorCoeffAtZero g (N + k)‖) * r ^ (N + k)) ≤
      2 * (1 - β) * r ^ N / (1 - r) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
    have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * (1 - β) * r ^ N)
    refine (Finset.sum_le_sum (g := fun k ↦ (2 * (1 - β) * r ^ N) * r ^ k) fun k _ ↦ ?_).trans
      ((hs.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity).trans_eq ?_)
    · have hc := harmonic_coeff_sum_le_of_ge_one hβ_half hf (n := N + k) (by omega)
      rw [pow_add r N k]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hb3 : μ * (if 0 < t then (1 : ℝ) else 0) *
        (∑ k ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2) *
        (r ^ N / (1 - r)) ≤
      4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) := by
    have hsum_t : ∑ k ∈ Finset.Icc 1 t,
          (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2 ≤
        4 * (1 - β) ^ 2 * (t : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 t,
            (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2
          ≤ ∑ _k ∈ Finset.Icc 1 t, (2 * (1 - β)) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (by positivity) ?_ 2
            exact harmonic_coeff_sum_le_of_ge_one hβ_half hf (Finset.mem_Icc.mp hk).1
        _ = 4 * (1 - β) ^ 2 * (t : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]; ring
    have hc_nn : 0 ≤ μ * (if 0 < t then (1 : ℝ) else 0) :=
      mul_nonneg hμ (by split_ifs <;> norm_num)
    have hr_nn : 0 ≤ r ^ N / (1 - r) := div_nonneg (pow_nonneg hr0 N) h1r.le
    calc μ * (if 0 < t then (1 : ℝ) else 0) *
          (∑ k ∈ Finset.Icc 1 t,
            (‖Complex.taylorCoeffAtZero h k‖ + ‖Complex.taylorCoeffAtZero g k‖) ^ 2) *
          (r ^ N / (1 - r))
        ≤ μ * (if 0 < t then (1 : ℝ) else 0) * (4 * (1 - β) ^ 2 * (t : ℝ)) *
            (r ^ N / (1 - r)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_t hc_nn) hr_nn
      _ = 4 * μ * (if 0 < t then (1 : ℝ) else 0) * (1 - β) ^ 2 * r ^ N * (t : ℝ) / (1 - r) := by
          ring
  have hb4 : lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) ≤
      (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) := by
    have hts : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
            ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k))) ≤
        4 * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2) := by
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
      have hs := (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left
        (4 * (1 - β) ^ 2 * r ^ (2 * t + 2))
      refine (Finset.sum_le_sum (g := fun k ↦ (4 * (1 - β) ^ 2 * r ^ (2 * t + 2)) *
          (r ^ 2) ^ k) fun k _ ↦ ?_).trans
        ((hs.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity).trans_eq ?_)
      · have hc := pow_le_pow_left₀ (by positivity)
          (harmonic_coeff_sum_le_of_ge_one hβ_half hf (n := t + 1 + k) (by omega)) 2
        rw [show 2 * (t + 1 + k) = (2 * t + 2) + 2 * k by omega, pow_add, pow_mul r 2 k]
        exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) (by nlinarith), div_eq_mul_inv]
    calc lam * (1 + r / (1 - r)) *
          (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (t + 1 + k)‖ +
              ‖Complex.taylorCoeffAtZero g (t + 1 + k)‖) ^ 2 * r ^ (2 * (t + 1 + k)))
        ≤ lam * (1 + r / (1 - r)) * (4 * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) :=
          mul_le_mul_of_nonneg_left hts (mul_nonneg hlam (by positivity))
      _ = (1 + r / (1 - r)) * (4 * lam * (1 - β) ^ 2 * r ^ (2 * t + 2) / (1 - r ^ 2)) := by
          ring
  have hmono_eq : harmonicGenEq μ lam β m N r ≤ 0 := by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact hR_eq.le
    · exact (harmonicGenEq_strictMonoOn hμ hlam hβ0.le hβ1 (m := m) hN ⟨hr0, hr1⟩
        ⟨hR_mem.1.le, hR_mem.2⟩ hlt).le.trans_eq hR_eq
  rw [harmonicGenEq_def] at hmono_eq
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  linarith

/-- **Corollary 3.1** (`main.tex:604–612`, harmonic counterpart of `\label{B-th-33.11}`):
when $\mu = \lambda = 0$, $|f(z)|^m + \sum_{n=N}^\infty (|a_n| + |b_n|) r^n \le
d(f(0), \partial f(\mathbb{D}))$ holds for $|z| \le r \le R^{m, N}_\beta$, across
$0 < \beta \le 1/2$ when $N = 1$ and across all $0 < \beta < 1$ when $N \ge 2$. -/
theorem harmonic_cor_3_7_bohr_ineq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hN_or_β : 2 ≤ N ∨ β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius 0 0 β m N) :
    ‖harmEval h g z‖ ^ m +
        (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
          ‖Complex.taylorCoeffAtZero g (N + k)‖) * r ^ (N + k)) ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  rcases hN_or_β with hN2 | hβ_half
  · have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec le_rfl le_rfl hβ0 hβ1 hm hN
    have hr1 : r < 1 := lt_of_le_of_lt hr hR_mem.2
    have hb1 := norm_harmEval_pow_le hβ0.le hβ1 m hf hzr hr0 hr1
    have hb2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
          ‖Complex.taylorCoeffAtZero g (N + k)‖) * r ^ (N + k)) ≤
        2 * (1 - β) * r ^ N / (1 - r) := by
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
      have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * (1 - β) * r ^ N)
      refine (Finset.sum_le_sum (g := fun k ↦ (2 * (1 - β) * r ^ N) * r ^ k) fun k _ ↦ ?_).trans
        ((hs.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity).trans_eq ?_)
      · have hc := harmonic_coeff_sum_le hf (n := N + k) (by omega)
        rw [pow_add r N k]
        exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    have hmono_eq : harmonicGenEq 0 0 β m N r ≤ 0 := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact hR_eq.le
      · exact (harmonicGenEq_strictMonoOn le_rfl le_rfl hβ0.le hβ1 (m := m) hN ⟨hr0, hr1⟩
          ⟨hR_mem.1.le, hR_mem.2⟩ hlt).le.trans_eq hR_eq
    rw [harmonicGenEq_def] at hmono_eq
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hmono_eq
    have hbd := beta_le_boundaryDist hβ0.le hf hnc
    linarith
  · have hgen := harmonic_general_bohr_ineq le_rfl le_rfl hβ0 hβ_half hm hN hf hnc hzr hr0 hr
    rw [harmonicBohrS_def] at hgen
    simpa using hgen

/-- **Sharpness of $R^{m, N}_\beta$ in Corollary 3.1** (`main.tex:611`) for $N \ge 2$ and
$\frac{1}{3} \le \beta < 1$ (and for $N = 1$ when $\beta = 1/2$). -/
theorem harmonic_cor_3_7_sharp {β r : ℝ} (hβ_ge : 1 / 3 ≤ β) (hβ1 : β < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hN_or_β : 2 ≤ N ∨ β = 1 / 2)
    (hr_gt : harmonicGenRadius 0 0 β m N < r) (hr1 : r < 1) :
    let h := extremalHarmonicH β
    InClassGtilde0 β h 0 ∧ (harmEval h 0 '' ball (0 : ℂ) 1)ᶜ.Nonempty ∧
      ∃ z ∈ ball (0 : ℂ) 1, ‖z‖ = r ∧
        boundaryDist (harmEval h 0 '' ball (0 : ℂ) 1) (harmEval h 0 0) <
          ‖harmEval h 0 z‖ ^ m +
            ∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k)‖) * r ^ (N + k) := by
  intro h
  have hβ0 : 0 < β := by linarith
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec le_rfl le_rfl hβ0 hβ1 hm hN
  obtain ⟨_, hnc, hbd_eq⟩ := extremalHarmonic_boundaryDist_eq_beta hβ_ge hβ1
  have hr0 : 0 < r := lt_trans hR_mem.1 hr_gt
  refine ⟨extremalHarmonicH_inClassGtilde0 hβ1, hnc, (r : ℂ), ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
  · exact Complex.norm_of_nonneg hr0.le
  · rw [hbd_eq, norm_extremalHarmonic_pos_real hβ0.le hβ1 hr0.le hr1]
    have hts : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (N + k)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k)‖) * r ^ (N + k)) =
        2 * (1 - β) * r ^ N / (1 - r) := by
      have hc : (fun k : ℕ ↦ (‖Complex.taylorCoeffAtZero h (N + k)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k)‖) * r ^ (N + k)) =
          fun k ↦ (2 * (1 - β) * r ^ N) * r ^ k := by
        ext k
        have hcoeff_eq : ‖Complex.taylorCoeffAtZero h (N + k)‖ = 2 * (1 - β) := by
          rw [taylorCoeff_extremalHarmonicH, ite_eq_right (by omega)]
          rcases hN_or_β with hN2 | rfl
          · rw [ite_eq_right (by omega), Complex.norm_of_nonneg (by linarith)]
          · split_ifs with hk1 <;> norm_num
        have h0 : Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (N + k) = 0 :=
          (Complex.taylorCoeffAtZero_const 0 (N + k)).trans (ite_self _)
        rw [hcoeff_eq, h0, norm_zero, add_zero, pow_add r N k]
        ring
      rw [hc, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
    rw [hts]
    have hpos : 0 < harmonicGenEq 0 0 β m N r := by
      have hs := harmonicGenEq_strictMonoOn le_rfl le_rfl hβ0.le hβ1 (m := m) hN
        ⟨hR_mem.1.le, hR_mem.2⟩ ⟨hr0.le, hr1⟩ hr_gt
      linarith [hR_eq]
    rw [harmonicGenEq_def] at hpos
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hpos
    have hrew : r * (β + (1 - β) * ((1 + r) / (1 - r))) =
        β * r + (1 - β) * ((1 + r) / (1 - r)) * r := by ring
    rw [hrew]; linarith

/-- **Corollary 3.2, first part** (`main.tex:614–622`, $m = 1, \mu = \lambda = 1$, repairing the
omitted `≤` on `main.tex:616`). -/
theorem harmonic_cor_3_8_first {β : ℝ} (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius 1 1 β 1 N) :
    harmonicBohrS h g 1 1 1 N r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_ineq zero_le_one zero_le_one hβ0 hβ_half (le_refl 1) hN hf hnc hzr hr0 hr

/-- **Corollary 3.2, second part** (`main.tex:623–630`, $m = 2, \mu = \lambda = 1$). -/
theorem harmonic_cor_3_8_second {β : ℝ} (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius 1 1 β 2 N) :
    harmonicBohrS h g 1 1 2 N r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_ineq zero_le_one zero_le_one hβ0 hβ_half (by omega) hN hf hnc hzr hr0 hr

/-- **Corollary 3.3, first part** (`main.tex:632–639`, $m = 1, N = 1, \mu = 0, \lambda = 1$,
repairing $r^N \mapsto r^1$ in `main.tex:638`). -/
theorem harmonic_cor_3_9_first {β : ℝ} (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius 0 1 β 1 1) :
    harmonicBohrS h g 0 1 1 1 r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_ineq le_rfl zero_le_one hβ0 hβ_half (le_refl 1) (le_refl 1) hf hnc hzr
    hr0 hr

/-- **Corollary 3.3, second part** (`main.tex:640–648`, $m = 2, N = 1, \mu = 0, \lambda = 1$,
repairing $r^N \mapsto r^1$ in `main.tex:645`). -/
theorem harmonic_cor_3_9_second {β : ℝ} (hβ0 : 0 < β) (hβ_half : β ≤ 1 / 2)
    {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (hr0 : 0 ≤ r)
    (hr : r ≤ harmonicGenRadius 0 1 β 2 1) :
    harmonicBohrS h g 0 1 2 1 r z ≤
      boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) :=
  harmonic_general_bohr_ineq le_rfl zero_le_one hβ0 hβ_half (by omega) (le_refl 1) hf hnc hzr
    hr0 hr

/-- **Non-sharpness of Corollary 3.3 for $0 < \beta < 1/2$** (`main.tex:639, 647`):
because every $f \in \tilde{G}^0_{\mathcal{H}}(\beta)$ satisfies $|a_1| + |b_1| = 1 < 2(1 - \beta)$,
for every $0 < \beta < 1/2$ and $m \ge 1$ there exists $R' \in (R^{m, 1, 0}_{0, 1, \beta}, 1)$
so $S^f_{0, 1, m, 1}(r, z) \le d(f(0), \partial f(\mathbb{D}))$ holds for $|z| \le r \le R'$. -/
theorem corollary_3_9_not_sharp_lt_half {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ R' ∈ Ioo (harmonicGenRadius 0 1 β m 1) 1,
      ∀ h g : ℂ → ℂ, InClassGtilde0 β h g → (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty →
        ∀ r ∈ Icc (0 : ℝ) R', ∀ z : ℂ, ‖z‖ ≤ r →
          harmonicBohrS h g 0 1 m 1 r z ≤
            boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨hR_mem, hR_eq⟩ := harmonicGenRadius_spec le_rfl zero_le_one hβ0 hβ1 hm (le_refl 1)
  set R₀ := harmonicGenRadius 0 1 β m 1
  have hR0_pos : 0 < R₀ := hR_mem.1
  let E : ℝ → ℝ := fun r ↦
    (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m +
      (r + 2 * (1 - β) * r ^ 2 / (1 - r)) +
      (1 + r / (1 - r)) * (r ^ 2 + 4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2)) - β
  have hE_R0 : E R₀ < 0 := by
    rw [harmonicGenEq_def] at hR_eq
    simp only [Nat.sub_self, Nat.zero_div, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul,
      zero_div, add_zero, pow_one, mul_one] at hR_eq
    have h1R0 : 0 < 1 - R₀ := sub_pos.mpr hR_mem.2
    have h1R02 : 0 < 1 - R₀ ^ 2 := by nlinarith [hR_mem.1, hR_mem.2]
    have hlin_gap : R₀ + 2 * (1 - β) * R₀ ^ 2 / (1 - R₀) < 2 * (1 - β) * R₀ / (1 - R₀) := by
      have hid : 2 * (1 - β) * R₀ / (1 - R₀) - (R₀ + 2 * (1 - β) * R₀ ^ 2 / (1 - R₀)) =
          (1 - 2 * β) * R₀ := by field_simp [h1R0.ne']; ring
      have : 0 < (1 - 2 * β) * R₀ := mul_pos (by linarith) hR0_pos
      linarith
    have hquad_gap : R₀ ^ 2 + 4 * (1 - β) ^ 2 * R₀ ^ 4 / (1 - R₀ ^ 2) <
        4 * (1 - β) ^ 2 * R₀ ^ 2 / (1 - R₀ ^ 2) := by
      have hid : 4 * (1 - β) ^ 2 * R₀ ^ 2 / (1 - R₀ ^ 2) -
          (R₀ ^ 2 + 4 * (1 - β) ^ 2 * R₀ ^ 4 / (1 - R₀ ^ 2)) =
          (4 * (1 - β) ^ 2 - 1) * R₀ ^ 2 := by field_simp [h1R02.ne']; ring
      have : 0 < (4 * (1 - β) ^ 2 - 1) * R₀ ^ 2 :=
        mul_pos (by nlinarith) (sq_pos_of_pos hR0_pos)
      linarith
    have hmul_gap : (1 + R₀ / (1 - R₀)) * (R₀ ^ 2 + 4 * (1 - β) ^ 2 * R₀ ^ 4 / (1 - R₀ ^ 2)) <
        (1 + R₀ / (1 - R₀)) * (4 * (1 - β) ^ 2 * R₀ ^ 2 / (1 - R₀ ^ 2)) :=
      mul_lt_mul_of_pos_left hquad_gap (by positivity)
    dsimp [E]; linarith
  have hE_cont : ContinuousAt E R₀ := by
    have h1R0 : 1 - R₀ ≠ 0 := by linarith [hR_mem.2]
    have h1R02 : 1 - R₀ ^ 2 ≠ 0 := by nlinarith [hR_mem.1, hR_mem.2]
    dsimp [E]; fun_prop (disch := assumption)
  have hev : ∀ᶠ r in 𝓝[>] R₀, E r < 0 :=
    (hE_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hE_R0)
  obtain ⟨R', hER', hR'_mem⟩ := (hev.and (Ioo_mem_nhdsGT hR_mem.2)).exists
  have hR'_pos : 0 < R' := lt_trans hR0_pos hR'_mem.1
  refine ⟨R', hR'_mem, fun h g hf hnc r hr z hzr ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hR'_mem.2
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hf_h0 := (inClassGtilde0_iff.mp hf).1
  have hh1 := (inClassH_iff.mp (inClassH0_iff.mp hf_h0).1).2.2
  have hg1 := (inClassH0_iff.mp hf_h0).2
  have ha1b1 : ‖Complex.taylorCoeffAtZero h 1‖ + ‖Complex.taylorCoeffAtZero g 1‖ = 1 := by
    rw [Complex.taylorCoeffAtZero_one, Complex.taylorCoeffAtZero_one, hh1, hg1, norm_one,
      norm_zero, add_zero]
  rw [harmonicBohrS_def]
  simp only [Nat.sub_self, Nat.zero_div, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul,
    add_zero, one_mul, zero_add]
  have hb1 := norm_harmEval_pow_le hβ0.le hβ1 m hf hzr hr0 hr1
  have hb2 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
        ‖Complex.taylorCoeffAtZero g (1 + k)‖) * r ^ (1 + k)) ≤
      r + 2 * (1 - β) * r ^ 2 / (1 - r) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
    cases K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [add_zero, pow_one, ha1b1, one_mul]
      have hs := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * (1 - β) * r ^ 2)
      have htail : ∑ j ∈ Finset.range M,
          (‖Complex.taylorCoeffAtZero h (1 + (j + 1))‖ +
            ‖Complex.taylorCoeffAtZero g (1 + (j + 1))‖) * r ^ (1 + (j + 1)) ≤
          2 * (1 - β) * r ^ 2 / (1 - r) := by
        refine (Finset.sum_le_sum (g := fun j ↦ (2 * (1 - β) * r ^ 2) * r ^ j) fun j _ ↦ ?_).trans
          ((hs.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans_eq ?_)
        · have hc := harmonic_coeff_sum_le hf (n := 1 + (j + 1)) (by omega)
          have hp : r ^ (1 + (j + 1)) = r ^ 2 * r ^ j := by
            rw [show 1 + (j + 1) = 2 + j by omega, pow_add]
          rw [hp]
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
        · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
      linarith
  have hb4 : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
          ‖Complex.taylorCoeffAtZero g (1 + k)‖) ^ 2 * r ^ (2 * (1 + k))) ≤
      r ^ 2 + 4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
    cases K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [add_zero, mul_one, ha1b1, one_pow]
      have hs := (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left
        (4 * (1 - β) ^ 2 * r ^ 4)
      have htail : ∑ j ∈ Finset.range M,
          (‖Complex.taylorCoeffAtZero h (1 + (j + 1))‖ +
            ‖Complex.taylorCoeffAtZero g (1 + (j + 1))‖) ^ 2 * r ^ (2 * (1 + (j + 1))) ≤
          4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2) := by
        refine (Finset.sum_le_sum (g := fun j ↦ (4 * (1 - β) ^ 2 * r ^ 4) * (r ^ 2) ^ j)
            fun j _ ↦ ?_).trans
          ((hs.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans_eq ?_)
        · have hc := pow_le_pow_left₀ (by positivity)
            (harmonic_coeff_sum_le hf (n := 1 + (j + 1)) (by omega)) 2
          have hp : r ^ (2 * (1 + (j + 1))) = r ^ 4 * (r ^ 2) ^ j := by
            rw [show 2 * (1 + (j + 1)) = 4 + 2 * j by omega, pow_add, pow_mul]
          rw [hp]
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
        · rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) (by nlinarith),
            div_eq_mul_inv]
      linarith
  have hE_mono : E r ≤ E R' := by
    dsimp [E]
    have hR'1 : R' < 1 := hR'_mem.2
    have h1R' : 0 < 1 - R' := sub_pos.mpr hR'1
    have h1R'2 : 0 < 1 - R' ^ 2 := by nlinarith
    have hr2_le : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr0 hr.2 2
    have h1 : (β * r + (1 - β) * ((1 + r) / (1 - r)) * r) ^ m ≤
        (β * R' + (1 - β) * ((1 + R') / (1 - R')) * R') ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have hdiv : (1 + r) / (1 - r) ≤ (1 + R') / (1 - R') :=
        div_le_div₀ (by positivity) (by linarith [hr.2]) h1R' (by linarith [hr.2])
      have hmul : ((1 + r) / (1 - r)) * r ≤ ((1 + R') / (1 - R')) * R' :=
        mul_le_mul hdiv hr.2 hr0 (by positivity)
      nlinarith [hr.2]
    have h2 : r + 2 * (1 - β) * r ^ 2 / (1 - r) ≤ R' + 2 * (1 - β) * R' ^ 2 / (1 - R') := by
      have hdiv : 2 * (1 - β) * r ^ 2 / (1 - r) ≤ 2 * (1 - β) * R' ^ 2 / (1 - R') :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hr2_le (by linarith)) h1R' (by linarith [hr.2])
      linarith [hr.2]
    have h3 : (1 + r / (1 - r)) * (r ^ 2 + 4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2)) ≤
        (1 + R' / (1 - R')) * (R' ^ 2 + 4 * (1 - β) ^ 2 * R' ^ 4 / (1 - R' ^ 2)) := by
      have ha : 1 + r / (1 - r) ≤ 1 + R' / (1 - R') :=
        add_le_add_right (div_le_div₀ hR'_pos.le hr.2 h1R' (by linarith [hr.2])) 1
      have hb : r ^ 2 + 4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2) ≤
          R' ^ 2 + 4 * (1 - β) ^ 2 * R' ^ 4 / (1 - R' ^ 2) :=
        add_le_add hr2_le
          (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr.2 4) (by positivity))
            h1R'2 (by linarith))
      exact mul_le_mul ha hb (by positivity) (by positivity)
    linarith
  have hmul4 : (1 + r / (1 - r)) *
      (∑' k : ℕ, (‖Complex.taylorCoeffAtZero h (1 + k)‖ +
        ‖Complex.taylorCoeffAtZero g (1 + k)‖) ^ 2 * r ^ (2 * (1 + k))) ≤
      (1 + r / (1 - r)) * (r ^ 2 + 4 * (1 - β) ^ 2 * r ^ 4 / (1 - r ^ 2)) :=
    mul_le_mul_of_nonneg_left hb4 (by positivity)
  have hbd := beta_le_boundaryDist hβ0.le hf hnc
  dsimp [E] at hE_mono hER'
  linarith

end GeneralHarmonicBohrRogosinski

end Papers.arxiv_2308_13188
