module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import Papers.arxiv_2307_02741.LuneClasses
public import Papers.arxiv_2307_02741.LuneIntegral

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import PaperLib.Analysis.UnivalentFunctions.Starlike
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Papers.arxiv_2307_02741.LogarithmicIdentities
import Papers.arxiv_2307_02741.PreliminaryLemmas

/-!
# Sharp Second Logarithmic Hankel Determinant Bound for $\mathcal{S}^*_{\text{\leftmoon}}$

Formalizes under standard Lean axioms Section 3 (`\label{th-2.1}`,
`\label{eq-3.1}`–`\label{eq-3.6}`) of Mandal and Ahamed (`arXiv:2307.02741v1`):

* Carathéodory representation and Taylor-coefficient identities $a_2, a_3, a_4$ for
  $f \in \mathcal{S}^*_{\text{\leftmoon}}$
  (`IsStarlikeLune.exists_caratheodory_coeff_two_three_four`, `\label{eq-3.1}`–`\label{eq-3.3}`).
* Expressions for $H_{2,1}(F_f / 2)$ in terms of Carathéodory coefficients $c_1, c_2, c_3$
  (`logHankelDet_starlikeLune_caratheodory`) and Libera–Złotkiewicz parameters
  $\tau_1, \tau_2, \tau_3$ (`logHankelDet_starlikeLune_tau`).
* Case analysis on $\tau_1 \in \{1\}$, $\tau_1 \in \{0\}$, and $\tau_1 \in (0, 1)$, establishing
  $|H_{2,1}(F_f / 2)| \le 1 / 16$ for all
  $f \in \mathcal{S}^*_{\text{\leftmoon}}$ (`norm_logHankelDet_le_of_isStarlikeLune`).
* Explicit closed-form extremal function `starlikeLuneExtremal` realizing
  $g(z) = z \exp\left(\int_0^z \frac{x^2 + \sqrt{1 + x^4} - 1}{x}\, dx\right) =
  z + \frac{1}{2} z^3 + \frac{1}{4} z^5 + \cdots \in \mathcal{S}^*_{\text{\leftmoon}}$ with
  $|H_{2,1}(F_g / 2)| = 1 / 16$, proving sharpness (`isGreatest_norm_logHankelDet_starlikeLune`).

## Main declarations

* `Papers.arxiv_2307_02741.IsStarlikeLune.exists_caratheodory_coeff_two_three_four`:
  Carathéodory–Taylor representation of $a_2, a_3, a_4$ for
  $f \in \mathcal{S}^*_{\text{\leftmoon}}$.
* `Papers.arxiv_2307_02741.norm_logHankelDet_le_of_isStarlikeLune`:
  $|H_{2,1}(F_f / 2)| \le 1 / 16$ for every $f \in \mathcal{S}^*_{\text{\leftmoon}}$.
* `Papers.arxiv_2307_02741.starlikeLuneExtremal`,
  `Papers.arxiv_2307_02741.isGreatest_norm_logHankelDet_starlikeLune`: extremal starlike lune
  function and sharpness of the $1 / 16$ bound.

## Source correspondence

In `main.tex` (Section 3):

* `\label{eq-3.1}`, `\label{eq-3.3}`:
  `starlikeLune_coeff_two_three_four_of_caratheodory`,
  `IsStarlikeLune.exists_caratheodory_coeff_two_three_four`.
* `\label{eq-3.4}`, `\label{eq-3.6}`:
  `logHankelDet_starlikeLune_caratheodory`, `logHankelDet_starlikeLune_tau`,
  `norm_starlikeLune_tau_le`.
* `\label{th-2.1}`, `\label{Eq-3.1}`:
  `norm_logHankelDet_le_of_isStarlikeLune`, `starlikeLuneExtremal`,
  `isStarlikeLune_starlikeLuneExtremal`, `taylorCoeffZero_starlikeLuneExtremal`,
  `norm_logHankelDet_starlikeLuneExtremal`, `isGreatest_norm_logHankelDet_starlikeLune`
  (with `luneSqIntegral` in `LuneIntegral.lean`).

## Formalization Notes

None (note that `main.tex` labels Section 3's main theorem as `\label{th-2.1}`).
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-! ### 1. Carathéodory–Taylor identities and Hankel reduction
(`\label{eq-3.1}`–`\label{eq-3.5}`) -/

section StarlikeCoeffIdentities

private lemma leibniz_one_two_three_zero {f g h : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hev : (f * g) =ᶠ[𝓝 (0 : ℂ)] h) :
    (deriv f 0 * g 0 + f 0 * deriv g 0 = deriv h 0) ∧
      (iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 =
        iteratedDeriv 2 h 0) ∧
      (iteratedDeriv 3 f 0 * g 0 + 3 * iteratedDeriv 2 f 0 * deriv g 0 +
        3 * deriv f 0 * iteratedDeriv 2 g 0 + f 0 * iteratedDeriv 3 g 0 = iteratedDeriv 3 h 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hev.deriv_eq
    rwa [(hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv] at h1
  · have h2 := hev.iteratedDeriv_eq 2
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h2
    norm_num [Nat.choose] at h2; linear_combination h2
  · have h3 := hev.iteratedDeriv_eq 3
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h3
    norm_num [Nat.choose] at h3; linear_combination h3

private lemma iteratedDeriv_id_mul_zero {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z : ℂ ↦ z * q z) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k q 0 := by
  have hid : ContDiffAt ℂ (k + 1) (id : ℂ → ℂ) 0 := contDiffAt_id
  rw [show (fun z : ℂ ↦ z * q z) = (id : ℂ → ℂ) * q from rfl,
    iteratedDeriv_mul hid hq.contDiffAt, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (id : ℂ → ℂ) 0 = 0 := by simp
  have h1 : iteratedDeriv 1 (id : ℂ → ℂ) 0 = 1 := by simp
  have hrest : ∀ i ∈ Finset.range k,
      ((k + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (id : ℂ → ℂ) 0 *
        iteratedDeriv (k + 1 - (i + 2)) q 0 = 0 := fun i _ ↦ by
    have hd1 : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    have hd2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ deriv_const _ _
    have hd_zero : iteratedDeriv (i + 2) (id : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2]; simp
    rw [hd_zero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hrest, h0, h1]
  have hch : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
  simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, mul_zero, add_zero, hch]
  push_cast; ring

/-- **Taylor coefficients $a_2, a_3, a_4$ under starlike lune Carathéodory subordination.**
If $f \in \mathcal{A}$ has nonvanishing `dslope f 0` on $\mathbb{D}$ and
$z f'(z) / f(z) = q((h(z) - 1) / (h(z) + 1))$ on $\mathbb{D}$ for $h \in \mathcal{P}$, then
$a_2 = \frac{1}{2} c_1$, $a_3 = \frac{1}{16} c_1^2 + \frac{1}{4} c_2$, and
$a_4 = \frac{1}{24} c_1 c_2 + \frac{1}{6} c_3 - \frac{1}{96} c_1^3$. -/
theorem starlikeLune_coeff_two_three_four_of_caratheodory {f h : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hh : IsNormalizedCaratheodory h)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = luneKernel (cayleySchwarzMap h z)) :
    taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero h 1 ∧
      taylorCoeffZero f 3 =
        (1 / 16 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 4 : ℂ) * taylorCoeffZero h 2 ∧
      taylorCoeffZero f 4 =
        (1 / 24 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
          (1 / 6 : ℂ) * taylorCoeffZero h 3 -
          (1 / 96 : ℂ) * (taylorCoeffZero h 1) ^ 3 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hω_diff, hω0, hω_norm, hh_rep⟩ := hh.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap h
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have hh_an : AnalyticAt ℂ h 0 :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1.analyticAt
      (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hh0 : h 0 = 1 := (isNormalizedCaratheodory_iff.mp hh).2
  set c₁ : ℂ := taylorCoeffZero h 1
  set c₂ : ℂ := taylorCoeffZero h 2
  set c₃ : ℂ := taylorCoeffZero h 3
  have hh1 : deriv h 0 = c₁ := by rw [← Complex.taylorCoeffZero_one]
  have hh2 : iteratedDeriv 2 h 0 = 2 * c₂ := by
    have := Complex.taylorCoeffZero_two (f := h); linear_combination 2 * this.symm
  have hh3 : iteratedDeriv 3 h 0 = 6 * c₃ := by
    have := Complex.taylorCoeffZero_three (f := h); linear_combination 6 * this.symm
  have hrel_h : (h * (fun z ↦ 1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω_maps hz))).ne_zero
    change h z * (1 - ω z) = 1 + ω z
    rw [hh_rep z hz, div_mul_cancel₀ _ h1ω]
  obtain ⟨hlh1, hlh2, hlh3⟩ :=
    leibniz_one_two_three_zero hh_an (analyticAt_const.sub hω_an) hrel_h
  have hd_sub : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun z ↦ 1 - ω z) 0 = -iteratedDeriv k ω 0 := by
    intro k hk; rcases k with _ | k; · omega
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv (fun z ↦ 1 - ω z) = -deriv ω from funext fun _ ↦ by simp]
    exact iteratedDeriv_neg k (deriv ω) 0
  have hd_add : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k (fun z ↦ 1 + ω z) 0 = iteratedDeriv k ω 0 := by
    intro k hk; rcases k with _ | k; · omega
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv (fun z ↦ 1 + ω z) = deriv ω from funext fun _ ↦ by simp]
  have hd1_sub := hd_sub 1 le_rfl; rw [iteratedDeriv_one, iteratedDeriv_one] at hd1_sub
  have hd1_add := hd_add 1 le_rfl; rw [iteratedDeriv_one, iteratedDeriv_one] at hd1_add
  have hd2_sub := hd_sub 2 (by omega); have hd2_add := hd_add 2 (by omega)
  have hd3_sub := hd_sub 3 (by omega); have hd3_add := hd_add 3 (by omega)
  change deriv h 0 * (1 - ω 0) + h 0 * deriv (fun z ↦ 1 - ω z) 0 = deriv (fun z ↦ 1 + ω z) 0
    at hlh1
  rw [hh0, hω0, hd1_sub, hd1_add, hh1] at hlh1
  have hω1 : deriv ω 0 = c₁ / 2 := by linear_combination -hlh1 / 2
  change iteratedDeriv 2 h 0 * (1 - ω 0) + 2 * deriv h 0 * deriv (fun z ↦ 1 - ω z) 0 +
      h 0 * iteratedDeriv 2 (fun z ↦ 1 - ω z) 0 = iteratedDeriv 2 (fun z ↦ 1 + ω z) 0 at hlh2
  rw [hh0, hω0, hd1_sub, hd2_sub, hd2_add, hh1, hh2, hω1] at hlh2
  have hω2 : iteratedDeriv 2 ω 0 = c₂ - c₁ ^ 2 / 2 := by linear_combination -hlh2 / 2
  change iteratedDeriv 3 h 0 * (1 - ω 0) + 3 * iteratedDeriv 2 h 0 * deriv (fun z ↦ 1 - ω z) 0 +
      3 * deriv h 0 * iteratedDeriv 2 (fun z ↦ 1 - ω z) 0 +
      h 0 * iteratedDeriv 3 (fun z ↦ 1 - ω z) 0 = iteratedDeriv 3 (fun z ↦ 1 + ω z) 0 at hlh3
  rw [hh0, hω0, hd1_sub, hd2_sub, hd3_sub, hd3_add, hh1, hh2, hh3, hω1, hω2] at hlh3
  have hω3 : iteratedDeriv 3 ω 0 = 3 * c₃ - 3 * c₁ * c₂ + (3 / 4 : ℂ) * c₁ ^ 3 := by
    linear_combination -hlh3 / 2
  let u : ℂ → ℂ := luneKernel ∘ ω
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    differentiableOn_luneKernel.comp hω_diff hω_maps
  have hu_an : AnalyticAt ℂ u 0 := hu_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hu0 : u 0 = 1 := by simp [u, hω0]
  have hrel_u : (u * u) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + 2 * (ω z * u z) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    change u z * u z = 1 + 2 * (ω z * u z)
    have hsq := luneKernel_sq_sub_one (hω_maps hz)
    change (u z) ^ 2 - 1 = 2 * ω z * u z at hsq
    linear_combination hsq
  obtain ⟨hlu1, hlu2, hlu3⟩ := leibniz_one_two_three_zero hu_an hu_an hrel_u
  obtain ⟨hlωu1, hlωu2, hlωu3⟩ := leibniz_one_two_three_zero hω_an hu_an Filter.EventuallyEq.rfl
  have hd_two : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ 1 + 2 * (ω z * u z)) 0 = 2 * iteratedDeriv k (ω * u) 0 := by
    intro k hk; rcases k with _ | k; · omega
    conv_lhs =>
      rw [iteratedDeriv_succ',
        show deriv (fun z ↦ 1 + 2 * (ω z * u z)) = (2 : ℂ) • deriv (ω * u) from
          funext fun z ↦ by
            change deriv (fun w ↦ 1 + 2 * ((ω * u) w)) z = _
            simp [smul_eq_mul]; rfl]
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, ← iteratedDeriv_succ']
  have hdt1 := hd_two 1 le_rfl; rw [iteratedDeriv_one, iteratedDeriv_one] at hdt1
  have hdt2 := hd_two 2 (by omega); have hdt3 := hd_two 3 (by omega)
  rw [hdt1, ← hlωu1, hu0, hω0, hω1] at hlu1
  have hu1 : deriv u 0 = c₁ / 2 := by linear_combination hlu1 / 2
  rw [hdt2, ← hlωu2, hu0, hω0, hω1, hω2, hu1] at hlu2
  have hu2 : iteratedDeriv 2 u 0 = c₂ - c₁ ^ 2 / 4 := by linear_combination hlu2 / 2
  rw [hdt3, ← hlωu3, hu0, hω0, hω1, hω2, hω3, hu1, hu2] at hlu3
  have hu3 : iteratedDeriv 3 u 0 = 3 * c₃ - (3 / 2 : ℂ) * c₁ * c₂ := by
    linear_combination hlu3 / 2
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := hf.dslope_zero
  have hf_eq : (fun z ↦ z * q z) =ᶠ[𝓝 (0 : ℂ)] f :=
    Filter.EventuallyEq.of_eq (funext hf.eq_mul_dslope).symm
  have hq1_f : deriv q 0 = taylorCoeffZero f 2 := by
    have h := (iteratedDeriv_id_mul_zero hq_an 1).symm.trans (hf_eq.iteratedDeriv_eq 2)
    rw [iteratedDeriv_one] at h; push_cast at h
    have ht := Complex.taylorCoeffZero_two (f := f)
    linear_combination h / 2 - ht
  have hq2_f : iteratedDeriv 2 q 0 = 2 * taylorCoeffZero f 3 := by
    have h := (iteratedDeriv_id_mul_zero hq_an 2).symm.trans (hf_eq.iteratedDeriv_eq 3)
    push_cast at h
    have ht := Complex.taylorCoeffZero_three (f := f)
    linear_combination h / 3 - 2 * ht
  have hq3_f : iteratedDeriv 3 q 0 = 6 * taylorCoeffZero f 4 := by
    have h := (iteratedDeriv_id_mul_zero hq_an 3).symm.trans (hf_eq.iteratedDeriv_eq 4)
    push_cast at h
    have ht := Complex.taylorCoeffZero_four (f := f)
    linear_combination h / 4 - 6 * ht
  have hrel_q : ((fun z ↦ u z - 1) * q) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv q z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hdf : deriv f z = q z + z * deriv q z := by
      have hdq : HasDerivAt q (deriv q z) z :=
        (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hmul : HasDerivAt (fun w ↦ w * q w) (q z + z * deriv q z) z := by
        simpa [one_mul] using (hasDerivAt_id' z).fun_mul hdq
      rw [← funext hf.eq_mul_dslope] at hmul
      exact hmul.deriv
    have hlog := hf.logDerivNormalized_eq_deriv_div_dslope hz (hd z hz)
    have hu_eq : deriv f z = u z * q z :=
      (div_eq_iff (hd z hz)).mp ((hlog.symm.trans (heq z hz)))
    change (u z - 1) * q z = z * deriv q z
    linear_combination -hu_eq + hdf
  obtain ⟨hlq1, hlq2, hlq3⟩ :=
    leibniz_one_two_three_zero (hu_an.sub analyticAt_const) hq_an hrel_q
  have hdu1 : deriv (fun z ↦ u z - 1) 0 = deriv u 0 := deriv_sub_const _
  have hdu2 : iteratedDeriv 2 (fun z ↦ u z - 1) 0 = iteratedDeriv 2 u 0 := by
    conv_lhs =>
      rw [iteratedDeriv_succ', show deriv (fun z ↦ u z - 1) = deriv u from
        funext fun _ ↦ deriv_sub_const _]
    rw [← iteratedDeriv_succ']
  have hdu3 : iteratedDeriv 3 (fun z ↦ u z - 1) 0 = iteratedDeriv 3 u 0 := by
    conv_lhs =>
      rw [iteratedDeriv_succ', show deriv (fun z ↦ u z - 1) = deriv u from
        funext fun _ ↦ deriv_sub_const _]
    rw [← iteratedDeriv_succ']
  have hrhs1 : deriv (fun z ↦ z * deriv q z) 0 = deriv q 0 := by
    have h := iteratedDeriv_id_mul_zero hq_an.deriv 0
    simpa using h
  have hrhs2 : iteratedDeriv 2 (fun z ↦ z * deriv q z) 0 = 2 * iteratedDeriv 2 q 0 := by
    have h := iteratedDeriv_id_mul_zero hq_an.deriv 1
    rwa [← iteratedDeriv_succ'] at h
  have hrhs3 : iteratedDeriv 3 (fun z ↦ z * deriv q z) 0 = 3 * iteratedDeriv 3 q 0 := by
    have h := iteratedDeriv_id_mul_zero hq_an.deriv 2
    rwa [← iteratedDeriv_succ'] at h
  change deriv (fun z ↦ u z - 1) 0 * q 0 + (u 0 - 1) * deriv q 0 =
    deriv (fun z ↦ z * deriv q z) 0 at hlq1
  rw [hdu1, hq0, hu0, hrhs1, hu1, hq1_f] at hlq1
  have ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * c₁ := by linear_combination -hlq1
  change iteratedDeriv 2 (fun z ↦ u z - 1) 0 * q 0 +
      2 * deriv (fun z ↦ u z - 1) 0 * deriv q 0 + (u 0 - 1) * iteratedDeriv 2 q 0 =
      iteratedDeriv 2 (fun z ↦ z * deriv q z) 0 at hlq2
  rw [hdu1, hdu2, hq0, hu0, hrhs2, hu1, hu2, hq1_f, hq2_f, ha2] at hlq2
  have ha3 : taylorCoeffZero f 3 = (1 / 16 : ℂ) * c₁ ^ 2 + (1 / 4 : ℂ) * c₂ := by
    linear_combination -hlq2 / 4
  change iteratedDeriv 3 (fun z ↦ u z - 1) 0 * q 0 +
      3 * iteratedDeriv 2 (fun z ↦ u z - 1) 0 * deriv q 0 +
      3 * deriv (fun z ↦ u z - 1) 0 * iteratedDeriv 2 q 0 +
      (u 0 - 1) * iteratedDeriv 3 q 0 = iteratedDeriv 3 (fun z ↦ z * deriv q z) 0 at hlq3
  rw [hdu1, hdu2, hdu3, hq0, hu0, hrhs3, hu1, hu2, hu3, hq1_f, hq2_f, hq3_f, ha2, ha3] at hlq3
  have ha4 : taylorCoeffZero f 4 =
      (1 / 24 : ℂ) * c₁ * c₂ + (1 / 6 : ℂ) * c₃ - (1 / 96 : ℂ) * c₁ ^ 3 := by
    linear_combination -hlq3 / 18
  exact ⟨ha2, ha3, ha4⟩

/-- **Carathéodory parameterization of $\mathcal{S}^*_{\text{\leftmoon}}$.**
Every $f \in \mathcal{S}^*_{\text{\leftmoon}}$ admits $h \in \mathcal{P}$ realizing
$z f'(z) / f(z) = q((h(z) - 1) / (h(z) + 1))$ on $\mathbb{D}$ together with the Taylor-coefficient
formulas for $a_2, a_3, a_4$ in terms of $c_1, c_2, c_3$. -/
theorem IsStarlikeLune.exists_caratheodory_coeff_two_three_four {f : ℂ → ℂ}
    (hf : IsStarlikeLune f) :
    ∃ h : ℂ → ℂ, IsNormalizedCaratheodory h ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized f z = luneKernel (cayleySchwarzMap h z)) ∧
      taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero h 1 ∧
      taylorCoeffZero f 3 =
        (1 / 16 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 4 : ℂ) * taylorCoeffZero h 2 ∧
      taylorCoeffZero f 4 =
        (1 / 24 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
          (1 / 6 : ℂ) * taylorCoeffZero h 3 -
          (1 / 96 : ℂ) * (taylorCoeffZero h 1) ^ 3 := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp (isStarlikeLune_iff.mp hf).isSubordinate
  let h : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hh : IsNormalizedCaratheodory h := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = luneKernel (cayleySchwarzMap h z) := fun z hz ↦ by
    have h1ω := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hden : h z + 1 ≠ 0 := by
      rw [show h z + 1 = 2 / (1 - ω z) by dsimp [h]; field_simp [h1ω]; ring]
      exact div_ne_zero two_ne_zero h1ω
    rw [show cayleySchwarzMap h z = ω z by
      rw [cayleySchwarzMap_apply]; dsimp [h] at hden ⊢; field_simp [h1ω, hden]; ring]
    exact hsub hz
  rcases starlikeLune_coeff_two_three_four_of_caratheodory hf.isNormalizedAnalytic
      (fun _ hz ↦ (isStarlikeLune_iff.mp hf).dslope_ne_zero hz) hh heq with ⟨ha2, ha3, ha4⟩
  exact ⟨h, hh, heq, ha2, ha3, ha4⟩

/-- Second logarithmic Hankel determinant in terms of Carathéodory coefficients for
$f \in \mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem logHankelDet_starlikeLune_caratheodory {f h : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero h 1)
    (ha3 : taylorCoeffZero f 3 =
      (1 / 16 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 4 : ℂ) * taylorCoeffZero h 2)
    (ha4 : taylorCoeffZero f 4 =
      (1 / 24 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
        (1 / 6 : ℂ) * taylorCoeffZero h 3 -
        (1 / 96 : ℂ) * (taylorCoeffZero h 1) ^ 3) :
    logHankelDet f 2 1 =
      (1 / 3072 : ℂ) * (-3 * (taylorCoeffZero h 1) ^ 4 -
        8 * (taylorCoeffZero h 1) ^ 2 * taylorCoeffZero h 2 -
        48 * (taylorCoeffZero h 2) ^ 2 +
        64 * taylorCoeffZero h 1 * taylorCoeffZero h 3) := by
  rw [logHankelDet_two_one_formula hf, ha2, ha3, ha4]
  ring

/-- Second logarithmic Hankel determinant in terms of Libera–Złotkiewicz parameters
$\tau_1, \tau_2, \tau_3$ for $f \in \mathcal{S}^*_{\text{\leftmoon}}$. -/
theorem logHankelDet_starlikeLune_tau {f h : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {τ₁ : ℝ} {τ₂ τ₃ : ℂ}
    (ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero h 1)
    (ha3 : taylorCoeffZero f 3 =
      (1 / 16 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 4 : ℂ) * taylorCoeffZero h 2)
    (ha4 : taylorCoeffZero f 4 =
      (1 / 24 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
        (1 / 6 : ℂ) * taylorCoeffZero h 3 -
        (1 / 96 : ℂ) * (taylorCoeffZero h 1) ^ 3)
    (hc1 : taylorCoeffZero h 1 = 2 * (τ₁ : ℂ))
    (hc2 : taylorCoeffZero h 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc3 : taylorCoeffZero h 3 =
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    logHankelDet f 2 1 =
      (1 / 192 : ℂ) * (-3 * (τ₁ : ℂ) ^ 4 +
        4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        16 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) := by
  rw [logHankelDet_starlikeLune_caratheodory hf ha2 ha3 ha4, hc1, hc2, hc3]
  push_cast
  ring

end StarlikeCoeffIdentities

/-! ### 2. Cases 1–3 estimate and sharp bound $|H_{2,1}(F_f / 2)| \le 1 / 16$ -/

section StarlikeUpperBound

/-- Bound `≤ 1 / 16` on the Libera–Złotkiewicz polynomial for $\mathcal{S}^*_{\text{\leftmoon}}$
over $\tau_1 \in [0, 1]$ and $\tau_2, \tau_3 \in \overline{\mathbb{D}}$. -/
theorem norm_starlikeLune_tau_le {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : τ₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hτ₃ : τ₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 192 : ℂ) * (-3 * (τ₁ : ℂ) ^ 4 +
        4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        16 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
      1 / 16 := by
  have hτ₂_norm : ‖τ₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₂
  have hτ₃_norm : ‖τ₃‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₃
  have h1_τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  rcases eq_or_lt_of_le hτ₁.2 with rfl | hτ₁_lt
  · -- Case 1: τ₁ = 1 ⟹ |H_{2,1}(F_f/2)| = 1/64 ≤ 1/16
    have heq : (1 / 192 : ℂ) * (-3 * ((1 : ℝ) : ℂ) ^ 4 +
        4 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * τ₂ -
        4 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((3 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        16 * ((1 : ℝ) : ℂ) * τ₃ * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) =
        (-1 / 64 : ℂ) := by push_cast; ring
    rw [heq]
    norm_num
  · rcases eq_or_lt_of_le hτ₁.1 with h0 | hτ₁_pos
    · -- Case 2: τ₁ = 0 ⟹ |H_{2,1}(F_f/2)| = |τ₂|^2 / 16 ≤ 1/16
      subst h0
      have heq : (1 / 192 : ℂ) * (-3 * ((0 : ℝ) : ℂ) ^ 4 +
          4 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * τ₂ -
          4 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((3 + (0 : ℝ) ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
          16 * ((0 : ℝ) : ℂ) * τ₃ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) =
          (-1 / 16 : ℂ) * τ₂ ^ 2 := by push_cast; ring
      rw [heq, norm_mul, norm_pow]
      have h16 : ‖(-1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
      rw [h16]
      nlinarith [norm_nonneg τ₂]
    · -- Case 3: τ₁ ∈ (0, 1), Eq. (3.6) and Lemma 2.2(i)
      have h1_τ₁ : 0 < 1 - τ₁ ^ 2 := by nlinarith
      let A : ℝ := -3 * τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2))
      let B : ℝ := τ₁ / 4
      let C : ℝ := -(3 + τ₁ ^ 2) / (4 * τ₁)
      let Q : ℂ := -3 * (τ₁ : ℂ) ^ 4 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2
      have hQ_factor : Q =
          ((16 * τ₁ * (1 - τ₁ ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) := by
        have h1_ne : 1 - (τ₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1_τ₁.ne'
        have hτ₁_ne : (τ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ₁_pos.ne'
        dsimp only [Q, A, B, C]
        push_cast
        field_simp [h1_ne, hτ₁_ne]
        ring
      have hQ_norm : ‖Q‖ = 16 * τ₁ * (1 - τ₁ ^ 2) *
          ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ := by
        rw [hQ_factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hrem_norm : ‖16 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖ ≤ 16 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
        rw [h16, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le, Complex.norm_real,
          Real.norm_of_nonneg h1_τ₁.le, Complex.norm_real, Real.norm_of_nonneg h1_τ₂]
        have hmul_nonneg : 0 ≤ 16 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by positivity
        nlinarith [norm_nonneg τ₃]
      have htri : ‖(1 / 192 : ℂ) * (Q + 16 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
          (1 / 12 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
            (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by
        rw [norm_mul, show ‖(1 / 192 : ℂ)‖ = (1 / 192 : ℝ) by norm_num]
        have hadd := norm_add_le Q (16 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))
        rw [hQ_norm] at hadd
        linarith
      have hA_neg : A < 0 := by
        dsimp only [A]
        exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hτ₁_pos 3]) (by positivity)
      have hC_neg : C < 0 := by
        dsimp only [C]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      have hAC : 0 ≤ A * C := (mul_pos_of_neg_of_neg hA_neg hC_neg).le
      have hB_abs : |B| = τ₁ / 4 := abs_of_pos (by dsimp [B]; positivity)
      have hC_abs : |C| = (3 + τ₁ ^ 2) / (4 * τ₁) := by
        rw [abs_of_neg hC_neg]; dsimp only [C]; ring
      have hA_abs : |A| = 3 * τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)) := by
        rw [abs_of_neg hA_neg]; dsimp only [A]; ring
      have hB_ge : 2 * (1 - |C|) ≤ |B| := by
        rw [hB_abs, hC_abs]
        have hdiff : τ₁ / 4 - 2 * (1 - (3 + τ₁ ^ 2) / (4 * τ₁)) =
            (3 * τ₁ ^ 2 - 8 * τ₁ + 6) / (4 * τ₁) := by
          field_simp [hτ₁_pos.ne']; ring
        have hpos : 0 < (3 * τ₁ ^ 2 - 8 * τ₁ + 6) / (4 * τ₁) :=
          div_pos (by nlinarith [sq_nonneg (3 * τ₁ - 4)]) (by positivity)
        linarith
      have hY_le := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hτ₂
      rw [choiKimSugawa_case_one_ge hAC hB_ge, hA_abs, hB_abs, hC_abs] at hY_le
      have hpoly : (1 / 12 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
          (3 * τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)) + τ₁ / 4 + (3 + τ₁ ^ 2) / (4 * τ₁)) =
          (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 192 := by
        field_simp [h1_τ₁.ne', hτ₁_pos.ne']; ring
      have hstep : (1 / 12 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
          (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) ≤
          (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 192 := by
        rw [← hpoly]
        exact mul_le_mul_of_nonneg_left hY_le (by positivity)
      have hfinal : (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 192 ≤ 1 / 16 := by
        nlinarith [sq_nonneg τ₁, sq_nonneg (τ₁ ^ 2)]
      exact htri.trans (hstep.trans hfinal)

/-- **Upper bound on $|H_{2,1}(F_f / 2)|$ over $\mathcal{S}^*_{\text{\leftmoon}}$.**
Every starlike lune function $f \in \mathcal{S}^*_{\text{\leftmoon}}$ satisfies
$|H_{2,1}(F_f / 2)| \le 1 / 16$. -/
theorem norm_logHankelDet_le_of_isStarlikeLune {f : ℂ → ℂ} (hf : IsStarlikeLune f) :
    ‖logHankelDet f 2 1‖ ≤ 1 / 16 := by
  obtain ⟨h, hh, heq, _, _, _⟩ := hf.exists_caratheodory_coeff_two_three_four
  obtain ⟨u, hu, hhu, hhu_c1⟩ := hh.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfu : IsStarlikeLune fu := hf.conj_unit hu
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have huz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → u * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz; rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  have hdslope_fu : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fu 0 z = dslope f 0 (u * z) :=
    fun z _ ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [mul_zero, dslope_same, hfu.isNormalizedAnalytic.deriv_zero,
          hf.isNormalizedAnalytic.dslope_zero]
      · rw [hfu.isNormalizedAnalytic.dslope_eq_div hz0,
          hf.isNormalizedAnalytic.dslope_eq_div (mul_ne_zero hu_ne hz0)]
        dsimp only [fu]; field_simp [hu_ne, hz0]
  have heq_u : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized fu z = luneKernel (cayleySchwarzMap (fun w ↦ h (u * w)) z) :=
    fun z hz ↦ by
      have hdf : DifferentiableAt ℂ f (u * z) :=
        hf.isNormalizedAnalytic.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (huz_mem hz))
      have hdfu : HasDerivAt fu (u⁻¹ * (deriv f (u * z) * u)) z :=
        ((hdf.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul u)).const_mul u⁻¹).congr_deriv
          (by ring)
      have hlog : logDerivNormalized fu z = logDerivNormalized f (u * z) := by
        rw [hfu.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope hz
            ((isStarlikeLune_iff.mp hfu).dslope_ne_zero hz),
          hf.isNormalizedAnalytic.logDerivNormalized_eq_deriv_div_dslope (huz_mem hz)
            ((isStarlikeLune_iff.mp hf).dslope_ne_zero (huz_mem hz)),
          hdfu.deriv, hdslope_fu z hz]
        field_simp [hu_ne]
      rw [hlog, heq (u * z) (huz_mem hz), cayleySchwarzMap_apply, cayleySchwarzMap_apply]
  obtain ⟨ha2, ha3, ha4⟩ := starlikeLune_coeff_two_three_four_of_caratheodory
    hfu.isNormalizedAnalytic (fun _ hz ↦ (isStarlikeLune_iff.mp hfu).dslope_ne_zero hz) hhu heq_u
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, τ₃, hτ₃, hc1, hc2, hc3⟩ :=
    liberaZlotkiewicz_nonneg_repr hhu (norm_nonneg _) hhu_c1
  have hnorm_eq : ‖logHankelDet fu 2 1‖ = ‖logHankelDet f 2 1‖ := by
    rw [hf.isNormalizedAnalytic.logHankelDet_conj_unit_two_one hu, norm_mul, norm_pow, hu,
      one_pow, one_mul]
  rw [← hnorm_eq,
    logHankelDet_starlikeLune_tau hfu.isNormalizedAnalytic ha2 ha3 ha4 hc1 hc2 hc3]
  exact norm_starlikeLune_tau_le hτ₁ hτ₂ hτ₃

end StarlikeUpperBound

/-! ### 3. Closed-form extremal function $g \in \mathcal{S}^*_{\text{\leftmoon}}$ and sharpness -/

section StarlikeExtremal

/-- Closed-form extremal starlike lune function
$g(z) = z \exp\left(\int_0^z \frac{x^2 + \sqrt{1 + x^4} - 1}{x}\, dx\right)$. -/
noncomputable def starlikeLuneExtremal (z : ℂ) : ℂ :=
  z * Complex.exp (luneSqIntegral z)

/-- Definitional formula for `starlikeLuneExtremal`. -/
theorem starlikeLuneExtremal_def :
    starlikeLuneExtremal = fun z ↦ z * Complex.exp (luneSqIntegral z) := by
  ext z; dsimp only [starlikeLuneExtremal]

/-- `starlikeLuneExtremal` belongs to the class $\mathcal{S}^*_{\text{\leftmoon}}$, with
`logDerivNormalized starlikeLuneExtremal z = luneKernel (z ^ 2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem isStarlikeLune_starlikeLuneExtremal : IsStarlikeLune starlikeLuneExtremal := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp (luneSqIntegral z)
  have hE_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt E (E z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z) z := fun z hz ↦ by
    simpa [E, mul_comm] using (hasDerivAt_luneSqIntegral hz).cexp
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt starlikeLuneExtremal
        (E z + z * (E z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z)) z := fun z hz ↦ by
    rw [starlikeLuneExtremal_def]
    exact ((hasDerivAt_id' z).fun_mul (hE_deriv z hz)).congr_deriv (by ring)
  have hnorm : IsNormalizedAnalytic starlikeLuneExtremal :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt,
        by simp [starlikeLuneExtremal],
        by simpa [E, luneSqIntegral_zero] using (hg_deriv 0 (mem_ball_self one_pos)).deriv⟩
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope starlikeLuneExtremal 0 z = E z :=
    fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; simp [dslope_same, hnorm.deriv_zero, E, luneSqIntegral_zero]
      · rw [hnorm.dslope_eq_div hz0]
        dsimp only [starlikeLuneExtremal, E]; exact mul_div_cancel_left₀ _ hz0
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope starlikeLuneExtremal 0 z ≠ 0 :=
    fun z hz ↦ by rw [hdslope z hz]; exact Complex.exp_ne_zero _
  have hschwarz : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.pow 2, fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z], by simp⟩
  rw [isStarlikeLune_iff, isMaMindaStarlike_iff]
  refine ⟨hnorm, hdslope_ne, isSubordinate_iff.mpr ⟨fun z ↦ z ^ 2, hschwarz, fun z hz ↦ ?_⟩⟩
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
    (hg_deriv z hz).deriv, hdslope z hz]
  have hmul : z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z = luneKernel (z ^ 2) - 1 := by
    have h := sub_smul_dslope (fun x ↦ luneKernel (x ^ 2)) 0 z
    simpa [smul_eq_mul] using h
  have hE_ne : E z ≠ 0 := Complex.exp_ne_zero _
  calc (E z + z * (E z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z)) / E z
      = 1 + z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z := by field_simp [hE_ne]
    _ = luneKernel (z ^ 2) := by rw [hmul]; ring

/-- Initial Taylor coefficients of `starlikeLuneExtremal` matching
$g(z) = z + \frac{1}{2} z^3 + \frac{1}{4} z^5 + \cdots$. -/
theorem taylorCoeffZero_starlikeLuneExtremal :
    taylorCoeffZero starlikeLuneExtremal 2 = 0 ∧
      taylorCoeffZero starlikeLuneExtremal 3 = 1 / 2 ∧
      taylorCoeffZero starlikeLuneExtremal 4 = 0 ∧
      taylorCoeffZero starlikeLuneExtremal 5 = 1 / 4 := by
  let E : ℂ → ℂ := fun z ↦ Complex.exp ((1 : ℂ) * luneSqIntegral z)
  obtain ⟨_, hE1, hE2, hE3, hE4⟩ := exp_mul_luneSqIntegral_derivs 1
  have hE_an : AnalyticAt ℂ E 0 :=
    ((analyticAt_const.mul
      (differentiableOn_luneSqIntegral.analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).cexp)
  have hg_eq : starlikeLuneExtremal = fun z ↦ z * E z := by
    ext z; simp [starlikeLuneExtremal, E]
  have hd2 : iteratedDeriv 2 starlikeLuneExtremal 0 = 2 * deriv E 0 := by
    rw [hg_eq, iteratedDeriv_id_mul_zero hE_an 1, iteratedDeriv_one]; push_cast; ring
  have hd3 : iteratedDeriv 3 starlikeLuneExtremal 0 = 3 * iteratedDeriv 2 E 0 := by
    rw [hg_eq, iteratedDeriv_id_mul_zero hE_an 2]; push_cast; ring
  have hd4 : iteratedDeriv 4 starlikeLuneExtremal 0 = 4 * iteratedDeriv 3 E 0 := by
    rw [hg_eq, iteratedDeriv_id_mul_zero hE_an 3]; push_cast; ring
  have hd5 : iteratedDeriv 5 starlikeLuneExtremal 0 = 5 * iteratedDeriv 4 E 0 := by
    rw [hg_eq, iteratedDeriv_id_mul_zero hE_an 4]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_two, hd2, hE1]; norm_num
  · rw [Complex.taylorCoeffZero_three, hd3, hE2]; norm_num
  · rw [Complex.taylorCoeffZero_four, hd4, hE3]; norm_num
  · rw [taylorCoeffZero_def, hd5, hE4]; norm_num [Nat.factorial]

/-- `starlikeLuneExtremal` attains $|H_{2,1}(F_g / 2)| = 1 / 16$. -/
theorem norm_logHankelDet_starlikeLuneExtremal :
    ‖logHankelDet starlikeLuneExtremal 2 1‖ = 1 / 16 := by
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_starlikeLuneExtremal
  rw [logHankelDet_two_one_formula isStarlikeLune_starlikeLuneExtremal.isNormalizedAnalytic,
    ha2, ha3, ha4]
  norm_num

/-- **Sharp second logarithmic Hankel determinant bound for $\mathcal{S}^*_{\text{\leftmoon}}$.**
The sharp maximum of $|H_{2,1}(F_f / 2)|$ over $f \in \mathcal{S}^*_{\text{\leftmoon}}$ is
$1 / 16$. -/
theorem isGreatest_norm_logHankelDet_starlikeLune :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖logHankelDet f 2 1‖) '' {f | IsStarlikeLune f}) (1 / 16) :=
  ⟨⟨starlikeLuneExtremal, isStarlikeLune_starlikeLuneExtremal,
    norm_logHankelDet_starlikeLuneExtremal⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact norm_logHankelDet_le_of_isStarlikeLune hf⟩

end StarlikeExtremal

end Papers.arxiv_2307_02741
