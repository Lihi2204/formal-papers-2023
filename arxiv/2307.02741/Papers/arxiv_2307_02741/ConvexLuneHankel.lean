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
public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import Papers.arxiv_2307_02741.LuneClasses
public import Papers.arxiv_2307_02741.LuneIntegral

import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
import PaperLib.Analysis.UnivalentFunctions.Starlike
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Complex.HasPrimitives
import Papers.arxiv_2307_02741.LogarithmicIdentities
import Papers.arxiv_2307_02741.PreliminaryLemmas
import Papers.arxiv_2307_02741.StarlikeLuneHankel

/-!
# Sharp Second Logarithmic Hankel Determinant Bound for $\mathcal{C}_{\text{\leftmoon}}$

Formalizes under standard Lean axioms Section 4 (`\label{th-2.3}`,
`\label{eq-4.1}`–`\label{eq-4.7}`) of Mandal and Ahamed (`arXiv:2307.02741v1`):

* Carathéodory representation and Taylor-coefficient identities $a_2, a_3, a_4$ for
  $f \in \mathcal{C}_{\text{\leftmoon}}$
  (`IsConvexLune.exists_caratheodory_coeff_two_three_four`, `\label{eq-4.1}`–`\label{eq-4.3}`).
* Expressions for $H_{2,1}(F_f / 2)$ in terms of Carathéodory coefficients $c_1, c_2, c_3$
  (`logHankelDet_convexLune_caratheodory`) and Libera–Złotkiewicz parameters
  $\tau_1, \tau_2, \tau_3$ (`logHankelDet_convexLune_tau`).
* Case analysis on $\tau_1 \in \{1\}$, $\tau_1 \in \{0\}$, and $\tau_1 \in (0, 1)$, establishing
  $|H_{2,1}(F_f / 2)| \le 23 / 3264$ for all
  $f \in \mathcal{C}_{\text{\leftmoon}}$ (`norm_logHankelDet_le_of_isConvexLune`).
* Genuine extremal function `convexLuneExtremal` in $\mathcal{C}_{\text{\leftmoon}}$ generated via
  `caratheodoryExtremalTwo (√(2/17)) (-1)` attaining $|H_{2,1}(F_f / 2)| = 23 / 3264$, establishing
  sharpness (`isGreatest_norm_logHankelDet_convexLune`).
* Formal verification that the candidate $h(z) = \int_0^z \frac{h_0(x)}{x}\, dx$ in `\label{eq-4.7}`
  (`paperConvexCandidate`) satisfies $|H_{2,1}(F_h / 2)| = 23 / 3264$ (printed as `23/32640` on
  `main.tex` line 567) yet does **not** belong to $\mathcal{C}_{\text{\leftmoon}}$
  (`not_isConvexLune_paperConvexCandidate`), since every $f \in \mathcal{C}_{\text{\leftmoon}}$ with
  $a_2 = 0$ satisfies $|H_{2,1}(F_f / 2)| \le 1 / 144 < 23 / 3264$
  (`norm_logHankelDet_le_of_isConvexLune_of_coeff_two_eq_zero`).

## Main declarations

* `Papers.arxiv_2307_02741.IsConvexLune.exists_caratheodory_coeff_two_three_four`:
  Carathéodory–Taylor representation of $a_2, a_3, a_4$ for $f \in \mathcal{C}_{\text{\leftmoon}}$.
* `Papers.arxiv_2307_02741.norm_logHankelDet_le_of_isConvexLune`:
  $|H_{2,1}(F_f / 2)| \le 23 / 3264$ for every $f \in \mathcal{C}_{\text{\leftmoon}}$.
* `Papers.arxiv_2307_02741.convexLuneExtremal`,
  `Papers.arxiv_2307_02741.isGreatest_norm_logHankelDet_convexLune`: genuine extremal function in
  $\mathcal{C}_{\text{\leftmoon}}$ and sharpness of the $23 / 3264$ bound.
* `Papers.arxiv_2307_02741.paperConvexCandidate`,
  `Papers.arxiv_2307_02741.not_isConvexLune_paperConvexCandidate`: formal disproof of membership
  in $\mathcal{C}_{\text{\leftmoon}}$ for `\label{eq-4.7}`'s candidate witness.

## Source correspondence

In `main.tex` (Section 4):

* `\label{eq-4.1}`, `\label{eq-4.3}`:
  `convexLune_coeff_two_three_four_of_caratheodory`,
  `IsConvexLune.exists_caratheodory_coeff_two_three_four`.
* `\label{eq-4.4}`, `\label{eq-4.6}`:
  `logHankelDet_convexLune_caratheodory`, `logHankelDet_convexLune_tau`, `norm_convexLune_tau_le`.
* `\label{th-2.3}`, `\label{eq-4.7}`:
  `norm_logHankelDet_le_of_isConvexLune`, `convexLuneExtremal`,
  `isConvexLune_convexLuneExtremal`, `norm_logHankelDet_convexLuneExtremal`,
  `isGreatest_norm_logHankelDet_convexLune`, `paperConvexCandidateAux`, `paperConvexCandidate`,
  `taylorCoeffZero_paperConvexCandidate`, `norm_logHankelDet_paperConvexCandidate`,
  `not_isConvexLune_paperConvexCandidate`.

## Formalization Notes

In `\label{th-2.3}` and `\label{eq-4.7}`, the function $h(z) = \int_0^z \frac{h_0(x)}{x}\, dx$ has
$a_2 = 0$ and $|H_{2,1}(F_h / 2)| = 23 / 3264$ (printed as `23/32640` on `main.tex` line 567),
which exceeds the maximum $1 / 144$ attainable on $\{f \in \mathcal{C}_{\text{\leftmoon}} :
a_2(f) = 0\}$; hence $h \notin \mathcal{C}_{\text{\leftmoon}}$
(`not_isConvexLune_paperConvexCandidate`). Sharpness holds instead via `convexLuneExtremal`,
corresponding to $\tau_1 = \sqrt{2 / 17}$ and $\tau_2 = -1$; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

/-! ### 1. Carathéodory–Taylor identities and Hankel reduction
(`\label{eq-4.1}`–`\label{eq-4.5}`) -/

section ConvexCoeffIdentities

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

/-- **Taylor coefficients $a_2, a_3, a_4$ under convex lune Carathéodory subordination.**
If $f \in \mathcal{A}$ has nonvanishing derivative on $\mathbb{D}$ and
$1 + z f''(z) / f'(z) = q((h(z) - 1) / (h(z) + 1))$ on $\mathbb{D}$ for $h \in \mathcal{P}$, then
$a_2 = \frac{1}{4} c_1$, $a_3 = \frac{1}{48} c_1^2 + \frac{1}{12} c_2$, and
$a_4 = \frac{1}{96} c_1 c_2 + \frac{1}{24} c_3 - \frac{1}{384} c_1^3$. -/
theorem convexLune_coeff_two_three_four_of_caratheodory {f h : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hh : IsNormalizedCaratheodory h)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = luneKernel (cayleySchwarzMap h z)) :
    taylorCoeffZero f 2 = (1 / 4 : ℂ) * taylorCoeffZero h 1 ∧
      taylorCoeffZero f 3 =
        (1 / 48 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 12 : ℂ) * taylorCoeffZero h 2 ∧
      taylorCoeffZero f 4 =
        (1 / 96 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
          (1 / 24 : ℂ) * taylorCoeffZero h 3 -
          (1 / 384 : ℂ) * (taylorCoeffZero h 1) ^ 3 := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hf1_an : AnalyticAt ℂ (deriv f) 0 := hf1.analyticAt (isOpen_ball.mem_nhds h0)
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (deriv f z + z * deriv (deriv f) z) z := fun z hz ↦ by
    have hd1 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa [g, one_mul] using (hasDerivAt_id' z).fun_mul hd1
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hf1, by simp [g],
      by simpa [hf.deriv_zero] using (hg_deriv 0 h0).deriv⟩
  have hdslope_g : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z = deriv f z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_norm.deriv_zero, hf.deriv_zero]
    · rw [hg_norm.dslope_eq_div hz0]; dsimp only [g]; exact mul_div_cancel_left₀ _ hz0
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope_g z hz]; exact hf' z hz
  have heq_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g z = luneKernel (cayleySchwarzMap h z) := fun z hz ↦ by
    rw [hg_norm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope_ne z hz),
      (hg_deriv z hz).deriv, hdslope_g z hz]
    have hne := hf' z hz
    have h1 : (deriv f z + z * deriv (deriv f) z) / deriv f z =
        1 + z * deriv (deriv f) z / deriv f z := by field_simp [hne]
    rw [h1, heq z hz]
  obtain ⟨hg2, hg3, hg4⟩ :=
    starlikeLune_coeff_two_three_four_of_caratheodory hg_norm hdslope_ne hh heq_g
  have hg2_f : taylorCoeffZero g 2 = 2 * taylorCoeffZero f 2 := by
    rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_two]
    have h := iteratedDeriv_id_mul_zero hf1_an 1
    change iteratedDeriv 2 g 0 = ((1 + 1 : ℕ) : ℂ) * iteratedDeriv 1 (deriv f) 0 at h
    rw [← iteratedDeriv_succ'] at h; push_cast at h
    linear_combination h / 2
  have hg3_f : taylorCoeffZero g 3 = 3 * taylorCoeffZero f 3 := by
    rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_three]
    have h := iteratedDeriv_id_mul_zero hf1_an 2
    change iteratedDeriv 3 g 0 = ((2 + 1 : ℕ) : ℂ) * iteratedDeriv 2 (deriv f) 0 at h
    rw [← iteratedDeriv_succ'] at h; push_cast at h
    linear_combination h / 6
  have hg4_f : taylorCoeffZero g 4 = 4 * taylorCoeffZero f 4 := by
    rw [Complex.taylorCoeffZero_four, Complex.taylorCoeffZero_four]
    have h := iteratedDeriv_id_mul_zero hf1_an 3
    change iteratedDeriv 4 g 0 = ((3 + 1 : ℕ) : ℂ) * iteratedDeriv 3 (deriv f) 0 at h
    rw [← iteratedDeriv_succ'] at h; push_cast at h
    linear_combination h / 24
  exact ⟨by linear_combination (hg2 - hg2_f) / 2,
    by linear_combination (hg3 - hg3_f) / 3,
    by linear_combination (hg4 - hg4_f) / 4⟩

/-- **Carathéodory parameterization of $\mathcal{C}_{\text{\leftmoon}}$.**
Every $f \in \mathcal{C}_{\text{\leftmoon}}$ admits $h \in \mathcal{P}$ realizing
$1 + z f''(z) / f'(z) = q((h(z) - 1) / (h(z) + 1))$ on $\mathbb{D}$ together with the
Taylor-coefficient formulas for $a_2, a_3, a_4$ in terms of $c_1, c_2, c_3$. -/
theorem IsConvexLune.exists_caratheodory_coeff_two_three_four {f : ℂ → ℂ}
    (hf : IsConvexLune f) :
    ∃ h : ℂ → ℂ, IsNormalizedCaratheodory h ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = luneKernel (cayleySchwarzMap h z)) ∧
      taylorCoeffZero f 2 = (1 / 4 : ℂ) * taylorCoeffZero h 1 ∧
      taylorCoeffZero f 3 =
        (1 / 48 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 12 : ℂ) * taylorCoeffZero h 2 ∧
      taylorCoeffZero f 4 =
        (1 / 96 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
          (1 / 24 : ℂ) * taylorCoeffZero h 3 -
          (1 / 384 : ℂ) * (taylorCoeffZero h 1) ^ 3 := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp (isConvexLune_iff.mp hf).isSubordinate
  let h : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hh : IsNormalizedCaratheodory h := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = luneKernel (cayleySchwarzMap h z) := fun z hz ↦ by
    have h1ω := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hden : h z + 1 ≠ 0 := by
      rw [show h z + 1 = 2 / (1 - ω z) by dsimp [h]; field_simp [h1ω]; ring]
      exact div_ne_zero two_ne_zero h1ω
    rw [show cayleySchwarzMap h z = ω z by
      rw [cayleySchwarzMap_apply]; dsimp [h] at hden ⊢; field_simp [h1ω, hden]; ring]
    exact hsub hz
  rcases convexLune_coeff_two_three_four_of_caratheodory hf.isNormalizedAnalytic
      (fun _ hz ↦ (isConvexLune_iff.mp hf).deriv_ne_zero hz) hh heq with ⟨ha2, ha3, ha4⟩
  exact ⟨h, hh, heq, ha2, ha3, ha4⟩

/-- Second logarithmic Hankel determinant in terms of Carathéodory coefficients for
$f \in \mathcal{C}_{\text{\leftmoon}}$. -/
theorem logHankelDet_convexLune_caratheodory {f h : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (ha2 : taylorCoeffZero f 2 = (1 / 4 : ℂ) * taylorCoeffZero h 1)
    (ha3 : taylorCoeffZero f 3 =
      (1 / 48 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 12 : ℂ) * taylorCoeffZero h 2)
    (ha4 : taylorCoeffZero f 4 =
      (1 / 96 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
        (1 / 24 : ℂ) * taylorCoeffZero h 3 -
        (1 / 384 : ℂ) * (taylorCoeffZero h 1) ^ 3) :
    logHankelDet f 2 1 =
      (1 / 36864 : ℂ) * (-7 * (taylorCoeffZero h 1) ^ 4 -
        8 * (taylorCoeffZero h 1) ^ 2 * taylorCoeffZero h 2 -
        64 * (taylorCoeffZero h 2) ^ 2 +
        96 * taylorCoeffZero h 1 * taylorCoeffZero h 3) := by
  rw [logHankelDet_two_one_formula hf, ha2, ha3, ha4]
  ring

/-- Second logarithmic Hankel determinant in terms of Libera–Złotkiewicz parameters
$\tau_1, \tau_2, \tau_3$ for $f \in \mathcal{C}_{\text{\leftmoon}}$. -/
theorem logHankelDet_convexLune_tau {f h : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {τ₁ : ℝ} {τ₂ τ₃ : ℂ}
    (ha2 : taylorCoeffZero f 2 = (1 / 4 : ℂ) * taylorCoeffZero h 1)
    (ha3 : taylorCoeffZero f 3 =
      (1 / 48 : ℂ) * (taylorCoeffZero h 1) ^ 2 + (1 / 12 : ℂ) * taylorCoeffZero h 2)
    (ha4 : taylorCoeffZero f 4 =
      (1 / 96 : ℂ) * taylorCoeffZero h 1 * taylorCoeffZero h 2 +
        (1 / 24 : ℂ) * taylorCoeffZero h 3 -
        (1 / 384 : ℂ) * (taylorCoeffZero h 1) ^ 3)
    (hc1 : taylorCoeffZero h 1 = 2 * (τ₁ : ℂ))
    (hc2 : taylorCoeffZero h 2 = 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc3 : taylorCoeffZero h 3 =
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    logHankelDet f 2 1 =
      (1 / 2304 : ℂ) * (-3 * (τ₁ : ℂ) ^ 4 +
        12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        8 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((2 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) := by
  rw [logHankelDet_convexLune_caratheodory hf ha2 ha3 ha4, hc1, hc2, hc3]
  push_cast
  ring

end ConvexCoeffIdentities

/-! ### 2. Cases 1–3 estimate and sharp bound $|H_{2,1}(F_f / 2)| \le 23 / 3264$ -/

section ConvexUpperBound

/-- Bound `≤ 23 / 3264` on the Libera–Złotkiewicz polynomial for $\mathcal{C}_{\text{\leftmoon}}$
over $\tau_1 \in [0, 1]$ and $\tau_2, \tau_3 \in \overline{\mathbb{D}}$. -/
theorem norm_convexLune_tau_le {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : τ₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hτ₃ : τ₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 2304 : ℂ) * (-3 * (τ₁ : ℂ) ^ 4 +
        12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        8 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((2 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
      23 / 3264 := by
  have hτ₂_norm : ‖τ₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₂
  have hτ₃_norm : ‖τ₃‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₃
  have h1_τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  rcases eq_or_lt_of_le hτ₁.2 with rfl | hτ₁_lt
  · -- Case 1: τ₁ = 1 ⟹ |H_{2,1}(F_f/2)| = 1/768 ≤ 23/3264
    have heq : (1 / 2304 : ℂ) * (-3 * ((1 : ℝ) : ℂ) ^ 4 +
        12 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * τ₂ -
        8 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((2 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
        24 * ((1 : ℝ) : ℂ) * τ₃ * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) =
        (-1 / 768 : ℂ) := by push_cast; ring
    rw [heq]
    norm_num
  · rcases eq_or_lt_of_le hτ₁.1 with h0 | hτ₁_pos
    · -- Case 2: τ₁ = 0 ⟹ |H_{2,1}(F_f/2)| = |τ₂|^2 / 144 ≤ 1/144 ≤ 23/3264
      subst h0
      have heq : (1 / 2304 : ℂ) * (-3 * ((0 : ℝ) : ℂ) ^ 4 +
          12 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * τ₂ -
          8 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((2 + (0 : ℝ) ^ 2 : ℝ) : ℂ) * τ₂ ^ 2 +
          24 * ((0 : ℝ) : ℂ) * τ₃ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) =
          (-1 / 144 : ℂ) * τ₂ ^ 2 := by push_cast; ring
      rw [heq, norm_mul, norm_pow]
      have h144 : ‖(-1 / 144 : ℂ)‖ = 1 / 144 := by norm_num
      rw [h144]
      nlinarith [norm_nonneg τ₂]
    · -- Case 3: τ₁ ∈ (0, 1)
      have h1_τ₁ : 0 < 1 - τ₁ ^ 2 := by nlinarith
      let A : ℝ := -τ₁ ^ 3 / (8 * (1 - τ₁ ^ 2))
      let B : ℝ := τ₁ / 2
      let C : ℝ := -(2 + τ₁ ^ 2) / (3 * τ₁)
      let Q : ℂ := -3 * (τ₁ : ℂ) ^ 4 + 12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        8 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((2 + τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ^ 2
      have hQ_factor : Q =
          ((24 * τ₁ * (1 - τ₁ ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) := by
        have h1_ne : 1 - (τ₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1_τ₁.ne'
        have hτ₁_ne : (τ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ₁_pos.ne'
        dsimp only [Q, A, B, C]
        push_cast
        field_simp [h1_ne, hτ₁_ne]
        ring
      have hQ_norm : ‖Q‖ = 24 * τ₁ * (1 - τ₁ ^ 2) *
          ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ := by
        rw [hQ_factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hrem_norm : ‖24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖ ≤ 24 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have h24 : ‖(24 : ℂ)‖ = 24 := by norm_num
        rw [h24, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le, Complex.norm_real,
          Real.norm_of_nonneg h1_τ₁.le, Complex.norm_real, Real.norm_of_nonneg h1_τ₂]
        have hmul_nonneg : 0 ≤ 24 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by positivity
        nlinarith [norm_nonneg τ₃]
      have htri : ‖(1 / 2304 : ℂ) * (Q + 24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
            ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
          (1 / 96 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
            (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by
        rw [norm_mul, show ‖(1 / 2304 : ℂ)‖ = (1 / 2304 : ℝ) by norm_num]
        have hadd := norm_add_le Q (24 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) *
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
      have hB_abs : |B| = τ₁ / 2 := abs_of_pos (by dsimp [B]; positivity)
      have hC_abs : |C| = (2 + τ₁ ^ 2) / (3 * τ₁) := by
        rw [abs_of_neg hC_neg]; dsimp only [C]; ring
      have hA_abs : |A| = τ₁ ^ 3 / (8 * (1 - τ₁ ^ 2)) := by
        rw [abs_of_neg hA_neg]; dsimp only [A]; ring
      have hB_ge : 2 * (1 - |C|) ≤ |B| := by
        rw [hB_abs, hC_abs]
        have hdiff : τ₁ / 2 - 2 * (1 - (2 + τ₁ ^ 2) / (3 * τ₁)) =
            (7 * τ₁ ^ 2 - 12 * τ₁ + 8) / (6 * τ₁) := by
          field_simp [hτ₁_pos.ne']; ring
        have hpos : 0 < (7 * τ₁ ^ 2 - 12 * τ₁ + 8) / (6 * τ₁) :=
          div_pos (by nlinarith [sq_nonneg (7 * τ₁ - 6)]) (by positivity)
        linarith
      have hY_le := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hτ₂
      rw [choiKimSugawa_case_one_ge hAC hB_ge, hA_abs, hB_abs, hC_abs] at hY_le
      have hpoly : (1 / 96 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
          (τ₁ ^ 3 / (8 * (1 - τ₁ ^ 2)) + τ₁ / 2 + (2 + τ₁ ^ 2) / (3 * τ₁)) =
          (16 + 4 * τ₁ ^ 2 - 17 * τ₁ ^ 4) / 2304 := by
        field_simp [h1_τ₁.ne', hτ₁_pos.ne']; ring
      have hstep : (1 / 96 : ℝ) * τ₁ * (1 - τ₁ ^ 2) *
          (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) ≤
          (16 + 4 * τ₁ ^ 2 - 17 * τ₁ ^ 4) / 2304 := by
        rw [← hpoly]
        exact mul_le_mul_of_nonneg_left hY_le (by positivity)
      have hfinal : (16 + 4 * τ₁ ^ 2 - 17 * τ₁ ^ 4) / 2304 ≤ 23 / 3264 := by
        nlinarith [sq_nonneg (17 * τ₁ ^ 2 - 2)]
      exact htri.trans (hstep.trans hfinal)

/-- **Upper bound on $|H_{2,1}(F_f / 2)|$ over $\mathcal{C}_{\text{\leftmoon}}$.**
Every convex lune function $f \in \mathcal{C}_{\text{\leftmoon}}$ satisfies
$|H_{2,1}(F_f / 2)| \le 23 / 3264$. -/
theorem norm_logHankelDet_le_of_isConvexLune {f : ℂ → ℂ} (hf : IsConvexLune f) :
    ‖logHankelDet f 2 1‖ ≤ 23 / 3264 := by
  obtain ⟨h, hh, heq, _, _, _⟩ := hf.exists_caratheodory_coeff_two_three_four
  obtain ⟨u, hu, hhu, hhu_c1⟩ := hh.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfu : IsConvexLune fu := hf.conj_unit hu
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have huz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → u * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz; rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  have hdfu : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv fu w = deriv f (u * w) := fun w hw ↦ by
    have hdf : DifferentiableAt ℂ f (u * w) :=
      hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (huz_mem hw))
    have hd : HasDerivAt fu (u⁻¹ * (deriv f (u * w) * u)) w :=
      ((hdf.hasDerivAt.comp w ((hasDerivAt_id' w).const_mul u)).const_mul u⁻¹).congr_deriv (by ring)
    rw [hd.deriv]; field_simp [hu_ne]
  have heq_u : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv fu) z / deriv fu z =
        luneKernel (cayleySchwarzMap (fun w ↦ h (u * w)) z) := fun z hz ↦ by
    have hev : deriv fu =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdfu
    have hdf1 : DifferentiableAt ℂ (deriv f) (u * z) :=
      (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (huz_mem hz))
    have hd2 : HasDerivAt (fun w ↦ deriv f (u * w)) (deriv (deriv f) (u * z) * u) z :=
      (hdf1.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul u)).congr_deriv (by ring)
    rw [hev.deriv_eq, hd2.deriv, hdfu z hz]
    have hmul : z * (deriv (deriv f) (u * z) * u) = (u * z) * deriv (deriv f) (u * z) := by ring
    rw [hmul, heq (u * z) (huz_mem hz), cayleySchwarzMap_apply, cayleySchwarzMap_apply]
  obtain ⟨ha2, ha3, ha4⟩ := convexLune_coeff_two_three_four_of_caratheodory
    hfu.isNormalizedAnalytic (fun _ hz ↦ (isConvexLune_iff.mp hfu).deriv_ne_zero hz) hhu heq_u
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, τ₃, hτ₃, hc1, hc2, hc3⟩ :=
    liberaZlotkiewicz_nonneg_repr hhu (norm_nonneg _) hhu_c1
  have hnorm_eq : ‖logHankelDet fu 2 1‖ = ‖logHankelDet f 2 1‖ := by
    rw [hf.isNormalizedAnalytic.logHankelDet_conj_unit_two_one hu, norm_mul, norm_pow, hu,
      one_pow, one_mul]
  rw [← hnorm_eq,
    logHankelDet_convexLune_tau hfu.isNormalizedAnalytic ha2 ha3 ha4 hc1 hc2 hc3]
  exact norm_convexLune_tau_le hτ₁ hτ₂ hτ₃

/-- Every $f \in \mathcal{C}_{\text{\leftmoon}}$ with vanishing second Taylor coefficient
$a_2(f) = 0$ satisfies $|H_{2,1}(F_f / 2)| \le 1 / 144$. -/
theorem norm_logHankelDet_le_of_isConvexLune_of_coeff_two_eq_zero {f : ℂ → ℂ}
    (hf : IsConvexLune f) (ha2_zero : taylorCoeffZero f 2 = 0) :
    ‖logHankelDet f 2 1‖ ≤ 1 / 144 := by
  obtain ⟨p, hp, _, ha2, ha3, ha4⟩ := hf.exists_caratheodory_coeff_two_three_four
  have hc1 : taylorCoeffZero p 1 = 0 := by linear_combination -4 * (ha2_zero.symm.trans ha2)
  rw [logHankelDet_convexLune_caratheodory hf.isNormalizedAnalytic ha2 ha3 ha4, hc1]
  have hsimp : (1 / 36864 : ℂ) * (-7 * (0 : ℂ) ^ 4 - 8 * (0 : ℂ) ^ 2 * taylorCoeffZero p 2 -
      64 * (taylorCoeffZero p 2) ^ 2 + 96 * (0 : ℂ) * taylorCoeffZero p 3) =
      (-1 / 576 : ℂ) * (taylorCoeffZero p 2) ^ 2 := by ring
  rw [hsimp, norm_mul, norm_pow, show ‖(-1 / 576 : ℂ)‖ = (1 / 576 : ℝ) by norm_num]
  have hc2 : ‖taylorCoeffZero p 2‖ ≤ 2 := norm_caratheodoryCoeff_le_two hp (by omega)
  nlinarith [norm_nonneg (taylorCoeffZero p 2)]

end ConvexUpperBound

/-! ### 3. Genuine extremal function in $\mathcal{C}_{\text{\leftmoon}}$ and sharpness of
$23 / 3264$ -/

section ConvexExtremal

/-- Extremal Carathéodory function `caratheodoryExtremalTwo (√(2 / 17)) (-1)` realizing the maximum
$23 / 3264$ at $\tau_1 = \sqrt{2 / 17}$ and $\tau_2 = -1$. -/
noncomputable def convexLuneExtremalCaratheodory : ℂ → ℂ :=
  caratheodoryExtremalTwo ((Real.sqrt (2 / 17) : ℝ) : ℂ) (-1)

/-- Definitional formula for `convexLuneExtremalCaratheodory`. -/
theorem convexLuneExtremalCaratheodory_def :
    convexLuneExtremalCaratheodory =
      caratheodoryExtremalTwo ((Real.sqrt (2 / 17) : ℝ) : ℂ) (-1) := by
  dsimp only [convexLuneExtremalCaratheodory]

/-- `convexLuneExtremalCaratheodory` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_convexLuneExtremalCaratheodory :
    IsNormalizedCaratheodory convexLuneExtremalCaratheodory := by
  have hlt : ‖((Real.sqrt (2 / 17) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num) |>.trans_eq Real.sqrt_one
  exact isNormalizedCaratheodory_caratheodoryExtremalTwo hlt (by norm_num)

/-- Genuine extremal function in $\mathcal{C}_{\text{\leftmoon}}$ solving
$1 + z f''(z) / f'(z) = q(\mathrm{cayleySchwarzMap}(p_{\sqrt{2/17}, -1})(z))$ on
`Metric.ball (0 : ℂ) 1` via `exists_isMaMindaConvex_eq_comp_cayleySchwarzMap`. -/
noncomputable def convexLuneExtremal : ℂ → ℂ :=
  (exists_isMaMindaConvex_eq_comp_cayleySchwarzMap differentiableOn_luneKernel luneKernel_zero
    isNormalizedCaratheodory_convexLuneExtremalCaratheodory).choose

/-- `convexLuneExtremal` belongs to $\mathcal{C}_{\text{\leftmoon}}$. -/
theorem isConvexLune_convexLuneExtremal : IsConvexLune convexLuneExtremal :=
  isConvexLune_iff.mpr
    (exists_isMaMindaConvex_eq_comp_cayleySchwarzMap differentiableOn_luneKernel luneKernel_zero
      isNormalizedCaratheodory_convexLuneExtremalCaratheodory).choose_spec.1

/-- Differential subordination identity satisfied by `convexLuneExtremal` on `Metric.ball 0 1`. -/
theorem one_add_mul_deriv_div_convexLuneExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv convexLuneExtremal) z / deriv convexLuneExtremal z =
      luneKernel (cayleySchwarzMap convexLuneExtremalCaratheodory z) :=
  (exists_isMaMindaConvex_eq_comp_cayleySchwarzMap differentiableOn_luneKernel luneKernel_zero
    isNormalizedCaratheodory_convexLuneExtremalCaratheodory).choose_spec.2 z hz

/-- `convexLuneExtremal` attains the upper bound $|H_{2,1}(F_f / 2)| = 23 / 3264$. -/
theorem norm_logHankelDet_convexLuneExtremal :
    ‖logHankelDet convexLuneExtremal 2 1‖ = 23 / 3264 := by
  let τ₁ : ℝ := Real.sqrt (2 / 17)
  have hτ₁_sq : τ₁ ^ 2 = 2 / 17 := Real.sq_sqrt (by norm_num)
  have hnorm_τ₁ : ‖(τ₁ : ℂ)‖ = τ₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨ha2, ha3, ha4⟩ := convexLune_coeff_two_three_four_of_caratheodory
    isConvexLune_convexLuneExtremal.isNormalizedAnalytic
    (fun _ hz ↦ (isConvexLune_iff.mp isConvexLune_convexLuneExtremal).deriv_ne_zero hz)
    isNormalizedCaratheodory_convexLuneExtremalCaratheodory
    (fun _ hz ↦ one_add_mul_deriv_div_convexLuneExtremal hz)
  have hc1 : taylorCoeffZero convexLuneExtremalCaratheodory 1 = 2 * (τ₁ : ℂ) := by
    rw [convexLuneExtremalCaratheodory_def]
    exact taylorCoeffZero_caratheodoryExtremalTwo_one (τ₁ : ℂ) (-1)
  have hc2 : taylorCoeffZero convexLuneExtremalCaratheodory 2 =
      2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (-1 : ℂ) := by
    rw [convexLuneExtremalCaratheodory_def, taylorCoeffZero_caratheodoryExtremalTwo_two, hnorm_τ₁]
  have hc3 : taylorCoeffZero convexLuneExtremalCaratheodory 3 =
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * (-1 : ℂ) -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * (-1 : ℂ) ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖(-1 : ℂ)‖ ^ 2 : ℝ) : ℂ) * (0 : ℂ) := by
    rw [convexLuneExtremalCaratheodory_def, taylorCoeffZero_caratheodoryExtremalTwo_three,
      hnorm_τ₁, conj_ofReal]
    ring
  rw [logHankelDet_convexLune_tau isConvexLune_convexLuneExtremal.isNormalizedAnalytic
    ha2 ha3 ha4 hc1 hc2 hc3]
  have hτ₁_c2 : (τ₁ : ℂ) ^ 2 = (2 / 17 : ℂ) := by
    rw [← ofReal_pow, hτ₁_sq]; norm_num
  have hτ₁_c4 : (τ₁ : ℂ) ^ 4 = (4 / 289 : ℂ) := by
    rw [show (τ₁ : ℂ) ^ 4 = ((τ₁ : ℂ) ^ 2) ^ 2 by ring, hτ₁_c2]; norm_num
  rw [hτ₁_sq, hτ₁_c2, hτ₁_c4, norm_neg, norm_one]
  norm_num

/-- **Sharp second logarithmic Hankel determinant bound for $\mathcal{C}_{\text{\leftmoon}}$.**
The sharp maximum of $|H_{2,1}(F_f / 2)|$ over $f \in \mathcal{C}_{\text{\leftmoon}}$ is
$23 / 3264$. -/
theorem isGreatest_norm_logHankelDet_convexLune :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖logHankelDet f 2 1‖) '' {f | IsConvexLune f}) (23 / 3264) :=
  ⟨⟨convexLuneExtremal, isConvexLune_convexLuneExtremal, norm_logHankelDet_convexLuneExtremal⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact norm_logHankelDet_le_of_isConvexLune hf⟩

end ConvexExtremal

/-! ### 4. Source discrepancies analysis of `\label{eq-4.7}` -/

section PaperCandidateDisproof

/-- Auxiliary function $h_0(z) = z \exp\left(\sqrt{\frac{69}{68}} G(z)\right)$ scaled from
`luneSqIntegral`. -/
noncomputable def paperConvexCandidateAux (z : ℂ) : ℂ :=
  z * Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral z)

/-- Definitional formula for `paperConvexCandidateAux`. -/
theorem paperConvexCandidateAux_def :
    paperConvexCandidateAux = fun z ↦
      z * Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral z) := by
  ext z; dsimp only [paperConvexCandidateAux]

private lemma differentiableOn_exp_sqrt_luneSqIntegral :
    DifferentiableOn ℂ (fun z ↦ Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral z))
      (Metric.ball 0 1) :=
  ((differentiableOn_const _).mul differentiableOn_luneSqIntegral).cexp

/-- Normalized primitive $h(z) = \int_0^z \frac{h_0(x)}{x}\, dx$ on `Metric.ball (0 : ℂ) 1` of
`dslope paperConvexCandidateAux 0`. -/
noncomputable def paperConvexCandidate (z : ℂ) : ℂ :=
  let F₀ := differentiableOn_exp_sqrt_luneSqIntegral.isExactOn_ball.choose
  F₀ z - F₀ 0

/-- Normalization `paperConvexCandidate 0 = 0`. -/
theorem paperConvexCandidate_zero : paperConvexCandidate 0 = 0 :=
  sub_self _

/-- On `Metric.ball (0 : ℂ) 1`, `paperConvexCandidate` has derivative
`dslope paperConvexCandidateAux 0 z = exp(√(69 / 68) · luneSqIntegral z)`. -/
theorem hasDerivAt_paperConvexCandidate {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt paperConvexCandidate (dslope paperConvexCandidateAux 0 z) z := by
  have hd : HasDerivAt paperConvexCandidate
      (Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral z)) z :=
    (differentiableOn_exp_sqrt_luneSqIntegral.isExactOn_ball.choose_spec z hz).sub_const _
  refine hd.congr_deriv ?_
  by_cases hz0 : z = 0
  · subst hz0
    let E : ℂ → ℂ := fun w ↦ Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral w)
    have hE_diff : DifferentiableAt ℂ E 0 :=
      differentiableOn_exp_sqrt_luneSqIntegral.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd0 : HasDerivAt paperConvexCandidateAux 1 0 := by
      rw [paperConvexCandidateAux_def]
      exact ((hasDerivAt_id' (0 : ℂ)).fun_mul hE_diff.hasDerivAt).congr_deriv
        (by simp [E, luneSqIntegral_zero])
    rw [dslope_same, hd0.deriv, luneSqIntegral_zero, mul_zero, Complex.exp_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field]
    simp only [paperConvexCandidateAux, zero_mul, sub_zero]
    exact (mul_div_cancel_left₀ _ hz0).symm

/-- `paperConvexCandidate` is normalized analytic ($h(0) = 0$, $h'(0) = 1$) with nonvanishing
derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedAnalytic_paperConvexCandidate :
    IsNormalizedAnalytic paperConvexCandidate ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv paperConvexCandidate z ≠ 0 := by
  have hd_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv paperConvexCandidate z =
        Complex.exp (((Real.sqrt (69 / 68) : ℝ) : ℂ) * luneSqIntegral z) := fun z hz ↦
    ((differentiableOn_exp_sqrt_luneSqIntegral.isExactOn_ball.choose_spec z hz).sub_const _).deriv
  refine ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hasDerivAt_paperConvexCandidate hz).differentiableAt.differentiableWithinAt,
        paperConvexCandidate_zero,
        by rw [hd_exp 0 (mem_ball_self one_pos), luneSqIntegral_zero, mul_zero, Complex.exp_zero]⟩,
    fun z hz ↦ by rw [hd_exp z hz]; exact Complex.exp_ne_zero _⟩

private lemma sqrt_69_div_68_eq :
    Real.sqrt (69 / 68) = Real.sqrt 69 / (2 * Real.sqrt 17) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div (by norm_num), show (68 : ℝ) = 4 * 17 by norm_num,
    Real.sqrt_mul (by norm_num), h4]

/-- Initial Taylor coefficients of `paperConvexCandidateAux` ($h_0$) at `0`. -/
theorem taylorCoeffZero_paperConvexCandidateAux :
    taylorCoeffZero paperConvexCandidateAux 2 = 0 ∧
      taylorCoeffZero paperConvexCandidateAux 3 =
        ((Real.sqrt 69 / (4 * Real.sqrt 17) : ℝ) : ℂ) ∧
      taylorCoeffZero paperConvexCandidateAux 4 = 0 ∧
      taylorCoeffZero paperConvexCandidateAux 5 =
        ((1 / 4 * (69 / 136 + Real.sqrt 69 / (4 * Real.sqrt 17)) : ℝ) : ℂ) := by
  let κ : ℝ := Real.sqrt (69 / 68)
  let E : ℂ → ℂ := fun z ↦ Complex.exp ((κ : ℂ) * luneSqIntegral z)
  obtain ⟨_, hE1, hE2, hE3, hE4⟩ := exp_mul_luneSqIntegral_derivs (κ : ℂ)
  have hE_an : AnalyticAt ℂ E 0 :=
    differentiableOn_exp_sqrt_luneSqIntegral.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd2 : iteratedDeriv 2 paperConvexCandidateAux 0 = 2 * deriv E 0 := by
    rw [paperConvexCandidateAux_def, iteratedDeriv_id_mul_zero hE_an 1, iteratedDeriv_one]
    push_cast; ring
  have hd3 : iteratedDeriv 3 paperConvexCandidateAux 0 = 3 * iteratedDeriv 2 E 0 := by
    rw [paperConvexCandidateAux_def, iteratedDeriv_id_mul_zero hE_an 2]; push_cast; ring
  have hd4 : iteratedDeriv 4 paperConvexCandidateAux 0 = 4 * iteratedDeriv 3 E 0 := by
    rw [paperConvexCandidateAux_def, iteratedDeriv_id_mul_zero hE_an 3]; push_cast; ring
  have hd5 : iteratedDeriv 5 paperConvexCandidateAux 0 = 5 * iteratedDeriv 4 E 0 := by
    rw [paperConvexCandidateAux_def, iteratedDeriv_id_mul_zero hE_an 4]; push_cast; ring
  have hκ_sq : κ ^ 2 = 69 / 68 := Real.sq_sqrt (by norm_num)
  have hκ_eq : κ = Real.sqrt 69 / (2 * Real.sqrt 17) := sqrt_69_div_68_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_two, hd2, hE1]; norm_num
  · rw [Complex.taylorCoeffZero_three, hd3, hE2]
    have hr : κ / 2 = Real.sqrt 69 / (4 * Real.sqrt 17) := by rw [hκ_eq]; ring
    rw [← hr]; push_cast; ring
  · rw [Complex.taylorCoeffZero_four, hd4, hE3]; norm_num
  · rw [taylorCoeffZero_def, hd5, hE4]
    have hr : (3 * κ + 3 * κ ^ 2) / 24 =
        1 / 4 * (69 / 136 + Real.sqrt 69 / (4 * Real.sqrt 17)) := by
      rw [hκ_sq, hκ_eq]; ring
    rw [← hr]; push_cast; norm_num [Nat.factorial]; ring

/-- Initial Taylor coefficients of `paperConvexCandidate` ($h$) at `0`. -/
theorem taylorCoeffZero_paperConvexCandidate :
    taylorCoeffZero paperConvexCandidate 2 = 0 ∧
      taylorCoeffZero paperConvexCandidate 3 =
        ((Real.sqrt 69 / (12 * Real.sqrt 17) : ℝ) : ℂ) ∧
      taylorCoeffZero paperConvexCandidate 4 = 0 ∧
      taylorCoeffZero paperConvexCandidate 5 =
        ((1 / 20 * (69 / 136 + Real.sqrt 69 / (4 * Real.sqrt 17)) : ℝ) : ℂ) := by
  let κ : ℝ := Real.sqrt (69 / 68)
  let E : ℂ → ℂ := fun z ↦ Complex.exp ((κ : ℂ) * luneSqIntegral z)
  obtain ⟨_, hE1, hE2, hE3, hE4⟩ := exp_mul_luneSqIntegral_derivs (κ : ℂ)
  have hdh_ev : deriv paperConvexCandidate =ᶠ[𝓝 (0 : ℂ)] E := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact ((differentiableOn_exp_sqrt_luneSqIntegral.isExactOn_ball.choose_spec z hz).sub_const
      _).deriv
  have hd2 : iteratedDeriv 2 paperConvexCandidate 0 = deriv E 0 := by
    rw [iteratedDeriv_succ', hdh_ev.iteratedDeriv_eq 1, iteratedDeriv_one]
  have hd3 : iteratedDeriv 3 paperConvexCandidate 0 = iteratedDeriv 2 E 0 := by
    rw [iteratedDeriv_succ', hdh_ev.iteratedDeriv_eq 2]
  have hd4 : iteratedDeriv 4 paperConvexCandidate 0 = iteratedDeriv 3 E 0 := by
    rw [iteratedDeriv_succ', hdh_ev.iteratedDeriv_eq 3]
  have hd5 : iteratedDeriv 5 paperConvexCandidate 0 = iteratedDeriv 4 E 0 := by
    rw [iteratedDeriv_succ', hdh_ev.iteratedDeriv_eq 4]
  have hκ_sq : κ ^ 2 = 69 / 68 := Real.sq_sqrt (by norm_num)
  have hκ_eq : κ = Real.sqrt 69 / (2 * Real.sqrt 17) := sqrt_69_div_68_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_two, hd2, hE1]; norm_num
  · rw [Complex.taylorCoeffZero_three, hd3, hE2]
    have hr : κ / 6 = Real.sqrt 69 / (12 * Real.sqrt 17) := by rw [hκ_eq]; ring
    rw [← hr]; push_cast; ring
  · rw [Complex.taylorCoeffZero_four, hd4, hE3]; norm_num
  · rw [taylorCoeffZero_def, hd5, hE4]
    have hr : (3 * κ + 3 * κ ^ 2) / 120 =
        1 / 20 * (69 / 136 + Real.sqrt 69 / (4 * Real.sqrt 17)) := by
      rw [hκ_sq, hκ_eq]; ring
    rw [← hr]; push_cast; norm_num [Nat.factorial]

/-- `paperConvexCandidate` satisfies $|H_{2,1}(F_h / 2)| = 23 / 3264$. -/
theorem norm_logHankelDet_paperConvexCandidate :
    ‖logHankelDet paperConvexCandidate 2 1‖ = 23 / 3264 := by
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_paperConvexCandidate
  rw [logHankelDet_two_one_formula isNormalizedAnalytic_paperConvexCandidate.1, ha2, ha3, ha4]
  have hsq : (Real.sqrt 69 / (12 * Real.sqrt 17)) ^ 2 = 23 / 816 := by
    have heq : Real.sqrt 69 / (12 * Real.sqrt 17) = Real.sqrt (69 / 68) / 6 := by
      rw [sqrt_69_div_68_eq]; ring
    rw [heq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← ofReal_pow, hsq]
  push_cast
  norm_num

/-- On `Metric.ball (0 : ℂ) 1`, $1 + z h''(z) / h'(z) = 1 + \sqrt{69 / 68}(q(z^2) - 1)$, scaling
$q(z^2) - 1$ by $\sqrt{69 / 68} > 1$. -/
theorem one_add_mul_deriv_div_paperConvexCandidate {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv paperConvexCandidate) z / deriv paperConvexCandidate z =
      1 + ((Real.sqrt (69 / 68) : ℝ) : ℂ) * (luneKernel (z ^ 2) - 1) := by
  let κ : ℂ := ((Real.sqrt (69 / 68) : ℝ) : ℂ)
  let E : ℂ → ℂ := fun w ↦ Complex.exp (κ * luneSqIntegral w)
  have hd_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv paperConvexCandidate w = E w := fun w hw ↦
    ((differentiableOn_exp_sqrt_luneSqIntegral.isExactOn_ball.choose_spec w hw).sub_const _).deriv
  have hev : deriv paperConvexCandidate =ᶠ[𝓝 z] E :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd_eq
  have hdE : HasDerivAt E (E z * (κ * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z)) z :=
    ((hasDerivAt_luneSqIntegral hz).const_mul κ).cexp
  have hmul : z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z = luneKernel (z ^ 2) - 1 := by
    have h := sub_smul_dslope (fun x ↦ luneKernel (x ^ 2)) 0 z
    simpa [smul_eq_mul] using h
  have hE_ne : E z ≠ 0 := Complex.exp_ne_zero _
  rw [hev.deriv_eq, hdE.deriv, hd_eq z hz]
  calc 1 + z * (E z * (κ * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z)) / E z
      = 1 + κ * (z * dslope (fun x ↦ luneKernel (x ^ 2)) 0 z) := by field_simp [hE_ne]
    _ = 1 + κ * (luneKernel (z ^ 2) - 1) := by rw [hmul]

/-- **Non-membership of `paperConvexCandidate` in $\mathcal{C}_{\text{\leftmoon}}$.**
The normalized primitive $h(z) = \int_0^z \frac{h_0(x)}{x}\, dx$ (`paperConvexCandidate`) does
**not** belong to $\mathcal{C}_{\text{\leftmoon}}$. -/
theorem not_isConvexLune_paperConvexCandidate : ¬ IsConvexLune paperConvexCandidate := fun hh ↦ by
  have hle := norm_logHankelDet_le_of_isConvexLune_of_coeff_two_eq_zero hh
    taylorCoeffZero_paperConvexCandidate.1
  rw [norm_logHankelDet_paperConvexCandidate] at hle
  norm_num at hle

end PaperCandidateDisproof

end Papers.arxiv_2307_02741
