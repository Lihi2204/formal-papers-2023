module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02725.HigherOrderMFCGLKernels

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Phase-Reduction Stability Boundaries for the MF-CGLE

Synchrony, splay ($N \ge 3$), and antisynchrony ($N = 2$) linear stability boundaries and
León–Pazó comparisons for the second- and third-order phase reductions of the globally diffusively
coupled mean-field complex Ginzburg–Landau equation (MF-CGLE) in Nicks, Allen, and Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.02725».HigherOrder.mfcgl_syncStabilityCoeff_eq`, `mfcglSyncQuad`,
  `mfcgl_eps_s2_iff`, `mfcgl_eps_s3_iff`, `leonPazoSyncQuad`, `mfcgl_sync_sub_two_leonPazo`,
  `mfcgl_sync_order2_eq_leonPazo`: higher-order synchrony stability coefficient, second- and
  third-order marginal stability boundaries, and comparison with León and Pazó (2019).
- `Papers.«arxiv-2310.02725».HigherOrder.mfcglSplayCoeff`, `mfcgl_splayCoeff_eq`,
  `mfcgl_splayEigenvalue_one_re`, `mfcgl_splayEigenvalue_mid_eq_zero`, `mfcglSplayQuad`,
  `mfcgl_eps_02_iff`, `mfcgl_eps_03_iff`, `leonPazoSplayQuad`, `mfcgl_splay_sub_two_leonPazo`,
  `mfcgl_splay_order2_eq_leonPazo`, `mfcgl_splay_c2_eq_one_factor`: closed-form $N \ge 3$ splay
  circulant coefficients, Fourier eigenvalues, second- and third-order stability boundaries,
  León–Pazó comparison, and the common $(1 + c_1)$ factor at $c_2 = 1$.
- `Papers.«arxiv-2310.02725».HigherOrder.mfcgl_antisyncEigenvalue_one_re`, `mfcglAntisyncQuad`,
  `mfcgl_eps_a2_iff`, `mfcgl_eps_a3_iff`, `counterexample_mfcgl_eps_a3_subscript_typo`: $N = 2$
  antisynchronous stability eigenvalue, second-order and sharp third-order stability boundaries,
  and counterexample to the linear-term subscript typo.

## Source correspondence

Corresponds to Subsection 4.1.2 (`The higher-order phase reduction`, lines 621–685) of
`PINetworks.tex` (`arXiv:2310.02725v1`):
- `\label{eq:hostabsync}` (lines 628–639): `mfcgl_syncStabilityCoeff_eq`, `mfcgl_eps_s2_iff`,
  `mfcgl_eps_s3_iff`, `leonPazoSyncQuad`, `mfcgl_sync_sub_two_leonPazo`.
- `\label{eq:e02}`, `\label{eq:e03}` (lines 652–661, 682): `mfcglSplayCoeff`,
  `mfcgl_splayCoeff_eq`, `mfcgl_splayEigenvalue_one_re`, `mfcgl_splayEigenvalue_mid_eq_zero`,
  `mfcgl_eps_02_iff`, `mfcgl_eps_03_iff`, `leonPazoSplayQuad`, `mfcgl_splay_sub_two_leonPazo`,
  `mfcgl_splay_c2_eq_one_factor`.
- $N = 2$ antisynchrony (lines 663–667): `mfcgl_antisyncEigenvalue_one_re`, `mfcgl_eps_a2_iff`,
  `mfcgl_eps_a3_iff`, `counterexample_mfcgl_eps_a3_subscript_typo`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.HigherOrder

open Dynamics MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Partial-derivative sums and synchrony stability -/

private noncomputable def auxP (c₁ x : ℝ) : ℝ := c₁ * Real.cos x - Real.sin x
private noncomputable def auxQ (c₁ x : ℝ) : ℝ := c₁ * Real.sin x + Real.cos x - 1
private noncomputable def auxH5 (c₁ c₂ x : ℝ) : ℝ :=
  2 + (c₁ * c₂ - 3) * Real.cos x - (3 * c₁ + c₂) * Real.sin x
private noncomputable def auxH6 (c₁ c₂ x : ℝ) : ℝ :=
  (c₁ + c₂) * Real.sin x + (1 - c₁ * c₂) * Real.cos x
private noncomputable def auxH7 (c₁ c₂ x : ℝ) : ℝ :=
  ((c₁ - c₂) * Real.cos x - (1 + c₁ * c₂) * Real.sin x) / 2
private noncomputable def auxH8 (c₁ c₂ x : ℝ) : ℝ :=
  (-(3 * c₁ + c₂) * Real.cos x + (3 - c₁ * c₂) * Real.sin x) / 2
private noncomputable def auxH9 (c₁ c₂ x : ℝ) : ℝ :=
  (c₁ + c₂) * Real.cos x + (c₁ * c₂ - 1) * Real.sin x
private noncomputable def auxP' (c₁ x : ℝ) : ℝ := -c₁ * Real.sin x - Real.cos x
private noncomputable def auxH5' (c₁ c₂ x : ℝ) : ℝ :=
  -(c₁ * c₂ - 3) * Real.sin x - (3 * c₁ + c₂) * Real.cos x
private noncomputable def auxH6' (c₁ c₂ x : ℝ) : ℝ :=
  (c₁ + c₂) * Real.cos x - (1 - c₁ * c₂) * Real.sin x
private noncomputable def auxH7' (c₁ c₂ x : ℝ) : ℝ :=
  (-(c₁ - c₂) * Real.sin x - (1 + c₁ * c₂) * Real.cos x) / 2
private noncomputable def auxH8' (c₁ c₂ x : ℝ) : ℝ :=
  ((3 * c₁ + c₂) * Real.sin x + (3 - c₁ * c₂) * Real.cos x) / 2
private noncomputable def auxH9' (c₁ c₂ x : ℝ) : ℝ :=
  -(c₁ + c₂) * Real.sin x + (c₁ * c₂ - 1) * Real.cos x

private lemma hasDerivAt_auxP (c₁ x : ℝ) : HasDerivAt (auxP c₁) (auxP' c₁ x) x :=
  (((Real.hasDerivAt_cos x).const_mul c₁).sub (Real.hasDerivAt_sin x)).congr_deriv (by
    dsimp [auxP']; ring)
private lemma hasDerivAt_auxQ (c₁ x : ℝ) : HasDerivAt (auxQ c₁) (auxP c₁ x) x :=
  ((((Real.hasDerivAt_sin x).const_mul c₁).add (Real.hasDerivAt_cos x)).sub
    (hasDerivAt_const x 1)).congr_deriv (by dsimp [auxP]; ring)
private lemma hasDerivAt_auxH5 (c₁ c₂ x : ℝ) : HasDerivAt (auxH5 c₁ c₂) (auxH5' c₁ c₂ x) x :=
  (((hasDerivAt_const x 2).add ((Real.hasDerivAt_cos x).const_mul (c₁ * c₂ - 3))).sub
    ((Real.hasDerivAt_sin x).const_mul (3 * c₁ + c₂))).congr_deriv (by dsimp [auxH5']; ring)
private lemma hasDerivAt_auxH6 (c₁ c₂ x : ℝ) : HasDerivAt (auxH6 c₁ c₂) (auxH6' c₁ c₂ x) x :=
  (((Real.hasDerivAt_sin x).const_mul (c₁ + c₂)).add
    ((Real.hasDerivAt_cos x).const_mul (1 - c₁ * c₂))).congr_deriv (by dsimp [auxH6']; ring)
private lemma hasDerivAt_auxH7 (c₁ c₂ x : ℝ) : HasDerivAt (auxH7 c₁ c₂) (auxH7' c₁ c₂ x) x :=
  ((((Real.hasDerivAt_cos x).const_mul (c₁ - c₂)).sub
    ((Real.hasDerivAt_sin x).const_mul (1 + c₁ * c₂))).div_const 2).congr_deriv
    (by dsimp [auxH7']; ring)
private lemma hasDerivAt_auxH8 (c₁ c₂ x : ℝ) : HasDerivAt (auxH8 c₁ c₂) (auxH8' c₁ c₂ x) x :=
  ((((Real.hasDerivAt_cos x).const_mul (-(3 * c₁ + c₂))).add
    ((Real.hasDerivAt_sin x).const_mul (3 - c₁ * c₂))).div_const 2).congr_deriv
    (by dsimp [auxH8']; ring)
private lemma hasDerivAt_auxH9 (c₁ c₂ x : ℝ) : HasDerivAt (auxH9 c₁ c₂) (auxH9' c₁ c₂ x) x :=
  (((Real.hasDerivAt_cos x).const_mul (c₁ + c₂)).add
    ((Real.hasDerivAt_sin x).const_mul (c₁ * c₂ - 1))).congr_deriv (by dsimp [auxH9']; ring)

private lemma hasDerivAt_sub_right {g : ℝ → ℝ} {d a t : ℝ} (hg : HasDerivAt g d (t - a)) :
    HasDerivAt (fun x ↦ g (x - a)) d t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := by
    simpa [sub_zero] using (hasDerivAt_id t).sub_const a
  simpa [Function.comp_def, mul_one] using hg.comp t h1

private lemma hasDerivAt_sub_left {g : ℝ → ℝ} {d a t : ℝ} (hg : HasDerivAt g d (a - t)) :
    HasDerivAt (fun x ↦ g (a - x)) (-d) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a - x) (-1) t := (hasDerivAt_id t).const_sub a
  simpa [Function.comp_def] using hg.comp t h1

private lemma deriv_mfcglHbar1 (c₁ c₂ t : ℝ) :
    deriv (mfcglHbar1 c₁ c₂) t = -(c₂ - c₁) * Real.sin t + (1 + c₁ * c₂) * Real.cos t :=
  (((((Real.hasDerivAt_cos t).sub (hasDerivAt_const t 1)).const_mul (c₂ - c₁)).add
    ((Real.hasDerivAt_sin t).const_mul (1 + c₁ * c₂))).congr_deriv (by ring)).deriv

private lemma pairPartialSum_mfcglHbar2 (c₁ c₂ a t : ℝ) :
    pairPartialSum (mfcglHbar2 c₁ c₂) a t =
      (1 + c₂ ^ 2) / 2 * (auxQ c₁ a * auxP' c₁ t + auxP c₁ t * auxP c₁ a) := by
  rw [pairPartialSum_def]
  have d1 := ((hasDerivAt_auxP c₁ t).const_mul ((1 + c₂ ^ 2) / 2 * auxQ c₁ a)).deriv
  have d2 := (((hasDerivAt_auxQ c₁ t).const_mul ((1 + c₂ ^ 2) / 2)).mul_const (auxP c₁ a)).deriv
  change deriv (fun χ ↦ (1 + c₂ ^ 2) / 2 * auxQ c₁ a * auxP c₁ χ) t +
    deriv (fun η ↦ (1 + c₂ ^ 2) / 2 * auxQ c₁ η * auxP c₁ a) t = _
  rw [d1, d2]; ring

private lemma pairPartialSum_mfcglHbar3 (c₁ c₂ a t : ℝ) :
    pairPartialSum (mfcglHbar3 c₁ c₂) a t = -(1 + c₂ ^ 2) / 2 *
      (-auxP c₁ (a - t) * auxP c₁ t + auxQ c₁ (a - t) * auxP' c₁ t +
        auxP c₁ (t - a) * auxP c₁ a) := by
  rw [pairPartialSum_def]
  have d1 := (((hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (a - t))).const_mul
    (-(1 + c₂ ^ 2) / 2)).fun_mul (hasDerivAt_auxP c₁ t)).deriv
  have d2 := (((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - a))).const_mul
    (-(1 + c₂ ^ 2) / 2)).mul_const (auxP c₁ a)).deriv
  change deriv (fun χ ↦ -(1 + c₂ ^ 2) / 2 * auxQ c₁ (a - χ) * auxP c₁ χ) t +
    deriv (fun η ↦ -(1 + c₂ ^ 2) / 2 * auxQ c₁ (η - a) * auxP c₁ a) t = _
  rw [d1, d2]; ring

private lemma triplePartialSum_mfcglHbar4 (c₁ c₂ a b t : ℝ) :
    triplePartialSum (mfcglHbar4 c₁ c₂) a b t = (1 + c₂ ^ 2) / 4 *
      (auxQ c₁ b * auxH5 c₁ c₂ a * auxP' c₁ t + auxQ c₁ a * auxQ c₁ b * auxH7' c₁ c₂ t +
       auxQ c₁ b * auxH5' c₁ c₂ t * auxP c₁ a + auxP c₁ t * auxQ c₁ b * auxH7 c₁ c₂ a +
       auxP c₁ t * auxH5 c₁ c₂ b * auxP c₁ a + auxQ c₁ b * auxP c₁ t * auxH7 c₁ c₂ a) := by
  rw [triplePartialSum_def]; let c := (1 + c₂ ^ 2) / 4
  have d1 := ((((hasDerivAt_auxP c₁ t).const_mul (auxQ c₁ b * auxH5 c₁ c₂ a)).fun_add
    ((hasDerivAt_auxH7 c₁ c₂ t).const_mul (auxQ c₁ a * auxQ c₁ b))).const_mul c).deriv
  have d2 := (((((hasDerivAt_auxH5 c₁ c₂ t).const_mul (auxQ c₁ b)).mul_const (auxP c₁ a)).fun_add
    (((hasDerivAt_auxQ c₁ t).mul_const (auxQ c₁ b)).mul_const (auxH7 c₁ c₂ a))).const_mul c).deriv
  have d3 := (((((hasDerivAt_auxQ c₁ t).mul_const (auxH5 c₁ c₂ b)).mul_const (auxP c₁ a)).fun_add
    (((hasDerivAt_auxQ c₁ t).const_mul (auxQ c₁ b)).mul_const (auxH7 c₁ c₂ a))).const_mul c).deriv
  change deriv (fun χ ↦ c * (auxQ c₁ b * auxH5 c₁ c₂ a * auxP c₁ χ +
      auxQ c₁ a * auxQ c₁ b * auxH7 c₁ c₂ χ)) t +
    deriv (fun η ↦ c * (auxQ c₁ b * auxH5 c₁ c₂ η * auxP c₁ a +
      auxQ c₁ η * auxQ c₁ b * auxH7 c₁ c₂ a)) t +
    deriv (fun ζ ↦ c * (auxQ c₁ ζ * auxH5 c₁ c₂ b * auxP c₁ a +
      auxQ c₁ b * auxQ c₁ ζ * auxH7 c₁ c₂ a)) t = _
  rw [d1, d2, d3]; dsimp only [c]; ring

private lemma triplePartialSum_mfcglHbar5 (c₁ c₂ a b t : ℝ) :
    triplePartialSum (mfcglHbar5 c₁ c₂) a b t = (1 + c₂ ^ 2) / 4 *
      (auxQ c₁ (b - a) * auxH6 c₁ c₂ a * auxP' c₁ t +
       (-auxP c₁ (b - t) * auxH6 c₁ c₂ t + auxQ c₁ (b - t) * auxH6' c₁ c₂ t) * auxP c₁ a +
       auxP c₁ (t - b) * auxH6 c₁ c₂ b * auxP c₁ a) := by
  rw [triplePartialSum_def]; let c := (1 + c₂ ^ 2) / 4
  have d1 := ((hasDerivAt_auxP c₁ t).const_mul (c * auxQ c₁ (b - a) * auxH6 c₁ c₂ a)).deriv
  have d2 := ((((hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (b - t))).const_mul c).fun_mul
    (hasDerivAt_auxH6 c₁ c₂ t)).mul_const (auxP c₁ a)).deriv
  have d3 := ((((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - b))).const_mul c).mul_const
    (auxH6 c₁ c₂ b)).mul_const (auxP c₁ a)).deriv
  change deriv (fun χ ↦ c * auxQ c₁ (b - a) * auxH6 c₁ c₂ a * auxP c₁ χ) t +
    deriv (fun η ↦ c * auxQ c₁ (b - η) * auxH6 c₁ c₂ η * auxP c₁ a) t +
    deriv (fun ζ ↦ c * auxQ c₁ (ζ - b) * auxH6 c₁ c₂ b * auxP c₁ a) t = _
  rw [d1, d2, d3]; dsimp only [c]; ring

private lemma triplePartialSum_mfcglHbar6 (c₁ c₂ a b t : ℝ) :
    triplePartialSum (mfcglHbar6 c₁ c₂) a b t = (1 + c₂ ^ 2) / 4 *
      ((auxP c₁ (b - t) * auxH5 c₁ c₂ (a - t) + auxQ c₁ (b - t) * auxH5' c₁ c₂ (a - t)) *
          auxP c₁ t - auxQ c₁ (b - t) * auxH5 c₁ c₂ (a - t) * auxP' c₁ t +
       (-auxP c₁ (a - t) * auxQ c₁ (b - t) - auxQ c₁ (a - t) * auxP c₁ (b - t)) * auxH8 c₁ c₂ t +
       auxQ c₁ (a - t) * auxQ c₁ (b - t) * auxH8' c₁ c₂ t +
       (-auxQ c₁ (b - a) * auxH5' c₁ c₂ (t - a) * auxP c₁ a +
        auxP c₁ (t - a) * auxQ c₁ (b - a) * auxH8 c₁ c₂ a) +
       (-auxP c₁ (t - a) * auxH5 c₁ c₂ (b - a) * auxP c₁ a +
        auxQ c₁ (b - a) * auxP c₁ (t - a) * auxH8 c₁ c₂ a)) := by
  rw [triplePartialSum_def]; let c := (1 + c₂ ^ 2) / 4
  have hQa := hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (a - t))
  have hQb := hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (b - t))
  have hH5a := hasDerivAt_sub_left (hasDerivAt_auxH5 c₁ c₂ (a - t))
  have d1 := ((((hQb.fun_neg.fun_mul hH5a).fun_mul (hasDerivAt_auxP c₁ t)).fun_add
    ((hQa.fun_mul hQb).fun_mul (hasDerivAt_auxH8 c₁ c₂ t))).const_mul c).deriv
  have d2 := (((((hasDerivAt_sub_right (hasDerivAt_auxH5 c₁ c₂ (t - a))).const_mul
    (-auxQ c₁ (b - a))).mul_const (auxP c₁ a)).fun_add
    (((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - a))).mul_const (auxQ c₁ (b - a))).mul_const
      (auxH8 c₁ c₂ a))).const_mul c).deriv
  have d3 := ((((((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - a))).fun_neg).mul_const
    (auxH5 c₁ c₂ (b - a))).mul_const (auxP c₁ a)).fun_add
    (((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - a))).const_mul (auxQ c₁ (b - a))).mul_const
      (auxH8 c₁ c₂ a))).const_mul c).deriv
  change deriv (fun χ ↦ c * (-auxQ c₁ (b - χ) * auxH5 c₁ c₂ (a - χ) * auxP c₁ χ +
      auxQ c₁ (a - χ) * auxQ c₁ (b - χ) * auxH8 c₁ c₂ χ)) t +
    deriv (fun η ↦ c * (-auxQ c₁ (b - a) * auxH5 c₁ c₂ (η - a) * auxP c₁ a +
      auxQ c₁ (η - a) * auxQ c₁ (b - a) * auxH8 c₁ c₂ a)) t +
    deriv (fun ζ ↦ c * (-auxQ c₁ (ζ - a) * auxH5 c₁ c₂ (b - a) * auxP c₁ a +
      auxQ c₁ (b - a) * auxQ c₁ (ζ - a) * auxH8 c₁ c₂ a)) t = _
  rw [d1, d2, d3]; dsimp only [c]; ring

private lemma triplePartialSum_mfcglHbar7 (c₁ c₂ a b t : ℝ) :
    triplePartialSum (mfcglHbar7 c₁ c₂) a b t = -(1 + c₂ ^ 2) / 4 *
      (-auxQ c₁ (b - a) * auxH6' c₁ c₂ (a - t) * auxP c₁ t +
       auxQ c₁ (b - a) * auxH6 c₁ c₂ (a - t) * auxP' c₁ t +
       (-auxP c₁ (b - t) * auxH6 c₁ c₂ (t - a) + auxQ c₁ (b - t) * auxH6' c₁ c₂ (t - a)) *
         auxP c₁ a +
       auxP c₁ (t - b) * auxH6 c₁ c₂ (b - a) * auxP c₁ a) := by
  rw [triplePartialSum_def]; let c := -(1 + c₂ ^ 2) / 4
  have d1 := (((hasDerivAt_sub_left (hasDerivAt_auxH6 c₁ c₂ (a - t))).const_mul
    (c * auxQ c₁ (b - a))).fun_mul (hasDerivAt_auxP c₁ t)).deriv
  have d2 := ((((hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (b - t))).const_mul c).fun_mul
    (hasDerivAt_sub_right (hasDerivAt_auxH6 c₁ c₂ (t - a)))).mul_const (auxP c₁ a)).deriv
  have d3 := ((((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - b))).const_mul c).mul_const
    (auxH6 c₁ c₂ (b - a))).mul_const (auxP c₁ a)).deriv
  change deriv (fun χ ↦ c * auxQ c₁ (b - a) * auxH6 c₁ c₂ (a - χ) * auxP c₁ χ) t +
    deriv (fun η ↦ c * auxQ c₁ (b - η) * auxH6 c₁ c₂ (η - a) * auxP c₁ a) t +
    deriv (fun ζ ↦ c * auxQ c₁ (ζ - b) * auxH6 c₁ c₂ (b - a) * auxP c₁ a) t = _
  rw [d1, d2, d3]; dsimp only [c]; ring

private lemma triplePartialSum_mfcglHbar8 (c₁ c₂ a b t : ℝ) :
    triplePartialSum (mfcglHbar8 c₁ c₂) a b t = (1 + c₂ ^ 2) / 4 *
      (-auxQ c₁ a * auxP c₁ (b - t) * auxH9 c₁ c₂ t +
       auxQ c₁ a * auxQ c₁ (b - t) * auxH9' c₁ c₂ t +
       auxP c₁ t * auxQ c₁ (b - a) * auxH9 c₁ c₂ a +
       auxQ c₁ b * auxP c₁ (t - a) * auxH9 c₁ c₂ a) := by
  rw [triplePartialSum_def]; let c := (1 + c₂ ^ 2) / 4
  have d1 := (((hasDerivAt_sub_left (hasDerivAt_auxQ c₁ (b - t))).const_mul
    (c * auxQ c₁ a)).fun_mul (hasDerivAt_auxH9 c₁ c₂ t)).deriv
  have d2 := ((((hasDerivAt_auxQ c₁ t).const_mul c).mul_const (auxQ c₁ (b - a))).mul_const
    (auxH9 c₁ c₂ a)).deriv
  have d3 := (((hasDerivAt_sub_right (hasDerivAt_auxQ c₁ (t - a))).const_mul
    (c * auxQ c₁ b)).mul_const (auxH9 c₁ c₂ a)).deriv
  change deriv (fun χ ↦ c * auxQ c₁ a * auxQ c₁ (b - χ) * auxH9 c₁ c₂ χ) t +
    deriv (fun η ↦ c * auxQ c₁ η * auxQ c₁ (b - a) * auxH9 c₁ c₂ a) t +
    deriv (fun ζ ↦ c * auxQ c₁ b * auxQ c₁ (ζ - a) * auxH9 c₁ c₂ a) t = _
  rw [d1, d2, d3]; dsimp only [c]; ring

private lemma triplePartialSum_zero (a b t : ℝ) :
    triplePartialSum (0 : ℝ → ℝ → ℝ → ℝ) a b t = 0 := by simp [triplePartialSum_def]

/-- Exact higher-order synchrony stability coefficient $\xi$ for the MF-CGLE:
$\xi = \varepsilon(1 + c_1 c_2) + \varepsilon^2 \frac{(1 + c_2^2)c_1^2}{2} +
\varepsilon^3 \frac{(c_1 c_2 - 1)(1 + c_2^2)c_1^2}{4}$. -/
theorem mfcgl_syncStabilityCoeff_eq (c₁ c₂ ε : ℝ) :
    syncStabilityCoeff ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
        (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
        (mfcglHbar8 c₁ c₂) =
      ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 + c₂ ^ 2) * c₁ ^ 2 / 2) +
        ε ^ 3 * ((c₁ * c₂ - 1) * (1 + c₂ ^ 2) * c₁ ^ 2 / 4) := by
  rw [syncStabilityCoeff_def, deriv_mfcglHbar1, pairPartialSum_mfcglHbar2,
    pairPartialSum_mfcglHbar3, triplePartialSum_mfcglHbar4, triplePartialSum_mfcglHbar5,
    triplePartialSum_mfcglHbar6, triplePartialSum_mfcglHbar7, triplePartialSum_mfcglHbar8]
  simp only [auxP, auxP', auxQ, auxH5, auxH5', auxH6, auxH6', auxH7, auxH7', auxH8, auxH8',
    auxH9, auxH9', sub_self, Real.cos_zero, Real.sin_zero]; ring

/-- Quadratic polynomial in $\varepsilon$ characterizing marginal linear stability of synchrony in
the third-order MF-CGLE phase reduction. -/
def mfcglSyncQuad (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 2 * (c₁ * c₂ - 1) * (1 + c₂ ^ 2) * c₁ ^ 2 + 2 * ε * (1 + c₂ ^ 2) * c₁ ^ 2 +
    4 * (1 + c₁ * c₂)

/-- Quadratic polynomial in $\varepsilon$ characterizing marginal linear stability of synchrony in
the third-order isochron-based phase reduction of León and Pazó (2019). -/
def leonPazoSyncQuad (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 3 * c₂ + ε * (1 + c₂ ^ 2) * c₁ ^ 2 + 2 * (1 + c₁ * c₂)

/-- Second-order synchrony marginal stability boundary $\varepsilon_{s,2}$: for $\varepsilon \ne 0$
and $c_1 \ne 0$, the truncated $O(\varepsilon^2)$ synchrony stability coefficient vanishes if and
only if $\varepsilon = -2(1 + c_1 c_2) / (c_1^2 (1 + c_2^2))$. -/
theorem mfcgl_eps_s2_iff {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) (hc₁ : c₁ ≠ 0) :
    syncStabilityCoeff ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂) 0 0 0 0 0 = 0 ↔
      ε = -2 * (1 + c₁ * c₂) / (c₁ ^ 2 * (1 + c₂ ^ 2)) := by
  have hden : c₁ ^ 2 * (1 + c₂ ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁) (by positivity)
  rw [syncStabilityCoeff_def, deriv_mfcglHbar1, pairPartialSum_mfcglHbar2,
    pairPartialSum_mfcglHbar3, triplePartialSum_zero]
  simp only [auxP, auxP', auxQ, sub_self, Real.cos_zero, Real.sin_zero]
  constructor
  · intro h
    have h' : ε * (ε * (c₁ ^ 2 * (1 + c₂ ^ 2)) + 2 * (1 + c₁ * c₂)) = 0 := by linarith
    exact (eq_div_iff hden).mpr (by linarith [(mul_eq_zero.mp h').resolve_left hε])
  · intro h; rw [h]; field_simp [hden]; ring

/-- Third-order synchrony marginal stability characterization: for $\varepsilon \ne 0$,
`syncStabilityCoeff` vanishes if and only if `mfcglSyncQuad c₁ c₂ ε = 0`. -/
theorem mfcgl_eps_s3_iff {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) :
    syncStabilityCoeff ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
        (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
        (mfcglHbar8 c₁ c₂) = 0 ↔ mfcglSyncQuad c₁ c₂ ε = 0 := by
  rw [mfcgl_syncStabilityCoeff_eq, mfcglSyncQuad]
  have hfac : ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 + c₂ ^ 2) * c₁ ^ 2 / 2) +
      ε ^ 3 * ((c₁ * c₂ - 1) * (1 + c₂ ^ 2) * c₁ ^ 2 / 4) =
      (ε / 4) * (ε ^ 2 * (c₁ * c₂ - 1) * (1 + c₂ ^ 2) * c₁ ^ 2 +
        2 * ε * (1 + c₂ ^ 2) * c₁ ^ 2 + 4 * (1 + c₁ * c₂)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (div_ne_zero hε (by norm_num))]

/-- Exact discrepancy between `mfcglSyncQuad` and twice `leonPazoSyncQuad`: their constant and
linear terms in $\varepsilon$ cancel identically, leaving
$-\varepsilon^2 (c_1 c_2 + 1)(1 + c_2^2) c_1^2$. -/
theorem mfcgl_sync_sub_two_leonPazo (c₁ c₂ ε : ℝ) :
    mfcglSyncQuad c₁ c₂ ε - 2 * leonPazoSyncQuad c₁ c₂ ε =
      -ε ^ 2 * (c₁ * c₂ + 1) * (1 + c₂ ^ 2) * c₁ ^ 2 := by
  dsimp only [mfcglSyncQuad, leonPazoSyncQuad]; ring

/-- At $O(\varepsilon^2)$, the truncated MF-CGLE synchrony stability condition agrees identically
with the linear truncation of `leonPazoSyncQuad`. -/
theorem mfcgl_sync_order2_eq_leonPazo {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) :
    syncStabilityCoeff ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂) 0 0 0 0 0 = 0 ↔
      leonPazoSyncQuad c₁ c₂ ε - ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 3 * c₂ = 0 := by
  rw [syncStabilityCoeff_def, deriv_mfcglHbar1, pairPartialSum_mfcglHbar2,
    pairPartialSum_mfcglHbar3, triplePartialSum_zero, leonPazoSyncQuad]
  simp only [auxP, auxP', auxQ, sub_self, Real.cos_zero, Real.sin_zero]
  have hfac : ε * (-(c₂ - c₁) * 0 + (1 + c₁ * c₂) * 1) +
      ε ^ 2 * ((1 + c₂ ^ 2) / 2 * ((c₁ * 0 + 1 - 1) * (-c₁ * 0 - 1) +
        (c₁ * 1 - 0) * (c₁ * 1 - 0)) +
        -(1 + c₂ ^ 2) / 2 * (-(c₁ * 1 - 0) * (c₁ * 1 - 0) + (c₁ * 0 + 1 - 1) * (-c₁ * 0 - 1) +
          (c₁ * 1 - 0) * (c₁ * 1 - 0))) + ε ^ 3 * (0 + 0 + 0 + 0 + 0) =
      (ε / 2) * (ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 3 * c₂ + ε * (1 + c₂ ^ 2) * c₁ ^ 2 +
        2 * (1 + c₁ * c₂) - ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 3 * c₂) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (div_ne_zero hε (by norm_num))]

/-! ### Trigonometric moment identities on splay phases and $N \ge 3$ splay stability -/

section MFCGLSplay

private lemma exp_two_pi_mul_I_div_ne_one {N q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) ≠ 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [Ne, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
  have hmul : (q : ℂ) = (n : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI (by
    linear_combination (div_eq_iff hN).mp hn)
  have hz : (q : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
  rcases le_or_gt n 0 with hn0 | hn1
  · have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by omega); omega
  · have : (N : ℤ) ≤ n * (N : ℤ) := le_mul_of_one_le_left (by omega) hn1; omega

private lemma sum_exp_nat_mul_splayPhase {N q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    ∑ k : Fin N, Complex.exp ((q * splayPhase N k : ℝ) * Complex.I) = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ))
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, show (N : ℂ) *
      (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) = (q : ℂ) * (2 * Real.pi * Complex.I) by
      field_simp [hN], Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hpow (k : Fin N) : Complex.exp ((q * splayPhase N k : ℝ) * Complex.I) = ζ ^ (k : ℕ) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, splayPhase_apply]; push_cast; congr 1; ring
  simp_rw [hpow]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m),
    geom_sum_eq (exp_two_pi_mul_I_div_ne_one hq0 hqN), hζN, sub_self, zero_div]

private lemma sum_cos_nat_mul_splayPhase {N q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    ∑ k : Fin N, Real.cos (q * splayPhase N k) = 0 := by
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
    congrArg Complex.re (sum_exp_nat_mul_splayPhase hq0 hqN)

private lemma sum_sin_nat_mul_splayPhase {N q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    ∑ k : Fin N, Real.sin (q * splayPhase N k) = 0 := by
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using
    congrArg Complex.im (sum_exp_nat_mul_splayPhase hq0 hqN)

private lemma sum_cos_splayPhase {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.cos (splayPhase N k) = 0 := by
  simpa using sum_cos_nat_mul_splayPhase (q := 1) (by omega) (by omega)
private lemma sum_sin_splayPhase {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.sin (splayPhase N k) = 0 := by
  simpa using sum_sin_nat_mul_splayPhase (q := 1) (by omega) (by omega)

private lemma sum_cos_sq_splayPhase {N : ℕ} (hN : 3 ≤ N) :
    ∑ k : Fin N, Real.cos (splayPhase N k) ^ 2 = (N : ℝ) / 2 := by
  have h2 := sum_cos_nat_mul_splayPhase (N := N) (q := 2) (by omega) (by omega)
  have hid (k : Fin N) : Real.cos (splayPhase N k) ^ 2 =
      (Real.cos ((2 : ℕ) * splayPhase N k) + 1) / 2 := by push_cast; rw [Real.cos_two_mul]; ring
  simp_rw [hid, add_div, Finset.sum_add_distrib, ← Finset.sum_div, h2, zero_div, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_sin_sq_splayPhase {N : ℕ} (hN : 3 ≤ N) :
    ∑ k : Fin N, Real.sin (splayPhase N k) ^ 2 = (N : ℝ) / 2 := by
  simp_rw [Real.sin_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_cos_sq_splayPhase hN]; ring

private lemma sum_cos_mul_sin_splayPhase {N : ℕ} (hN : 3 ≤ N) :
    ∑ k : Fin N, Real.cos (splayPhase N k) * Real.sin (splayPhase N k) = 0 := by
  have hid (k : Fin N) : Real.cos (splayPhase N k) * Real.sin (splayPhase N k) =
      Real.sin ((2 : ℕ) * splayPhase N k) / 2 := by push_cast; rw [Real.sin_two_mul]; ring
  simp_rw [hid, ← Finset.sum_div, sum_sin_nat_mul_splayPhase (N := N) (q := 2) (by omega)
    (by omega), zero_div]

private lemma sum_lin_splay {N : ℕ} (hN : 2 ≤ N) (a b d : ℝ) :
    ∑ k : Fin N, (a * Real.cos (splayPhase N k) + b * Real.sin (splayPhase N k) + d) =
      (N : ℝ) * d := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cos_splayPhase hN,
    sum_sin_splayPhase hN, mul_zero, add_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma sum_prod_lin_splay {N : ℕ} (hN : 3 ≤ N) (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    ∑ k : Fin N, (a₁ * Real.cos (splayPhase N k) + b₁ * Real.sin (splayPhase N k) + d₁) *
        (a₂ * Real.cos (splayPhase N k) + b₂ * Real.sin (splayPhase N k) + d₂) =
      (N : ℝ) * ((a₁ * a₂ + b₁ * b₂) / 2 + d₁ * d₂) := by
  have hid (k : Fin N) :
      (a₁ * Real.cos (splayPhase N k) + b₁ * Real.sin (splayPhase N k) + d₁) *
        (a₂ * Real.cos (splayPhase N k) + b₂ * Real.sin (splayPhase N k) + d₂) =
      a₁ * a₂ * Real.cos (splayPhase N k) ^ 2 + b₁ * b₂ * Real.sin (splayPhase N k) ^ 2 +
        (a₁ * b₂ + b₁ * a₂) * (Real.cos (splayPhase N k) * Real.sin (splayPhase N k)) +
        ((a₁ * d₂ + d₁ * a₂) * Real.cos (splayPhase N k) +
          (b₁ * d₂ + d₁ * b₂) * Real.sin (splayPhase N k) + d₁ * d₂) := by ring
  simp_rw [hid]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cos_sq_splayPhase hN,
    sum_sin_sq_splayPhase hN, sum_cos_mul_sin_splayPhase hN, sum_lin_splay (by omega : 2 ≤ N)]
  ring

private lemma sum_conv_splay {N : ℕ} (hN : 3 ≤ N) (A₁ B₁ D₁ A₂ B₂ D₂ α : ℝ) :
    ∑ k : Fin N, (A₁ * Real.cos (α - splayPhase N k) + B₁ * Real.sin (α - splayPhase N k) + D₁) *
        (A₂ * Real.cos (splayPhase N k) + B₂ * Real.sin (splayPhase N k) + D₂) =
      (N : ℝ) * (((A₁ * A₂ - B₁ * B₂) * Real.cos α + (A₁ * B₂ + B₁ * A₂) * Real.sin α) / 2 +
        D₁ * D₂) := by
  convert sum_prod_lin_splay hN (A₁ * Real.cos α + B₁ * Real.sin α)
    (A₁ * Real.sin α - B₁ * Real.cos α) D₁ A₂ B₂ D₂ using 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Real.cos_sub, Real.sin_sub]; ring
  · ring

private lemma sum_shift_lin_splay {N : ℕ} (hN : 2 ≤ N) (A B D α : ℝ) :
    ∑ l : Fin N, (A * Real.cos (splayPhase N l - α) + B * Real.sin (splayPhase N l - α) + D) =
      (N : ℝ) * D := by
  convert sum_lin_splay hN (A * Real.cos α - B * Real.sin α)
    (A * Real.sin α + B * Real.cos α) D using 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Real.cos_sub, Real.sin_sub]; ring

private lemma sum_auxQ_sub {N : ℕ} (hN : 2 ≤ N) (c₁ α : ℝ) :
    ∑ l : Fin N, auxQ c₁ (splayPhase N l - α) = -(N : ℝ) := by
  simpa [auxQ, add_comm, add_left_comm, sub_eq_add_neg] using sum_shift_lin_splay hN 1 c₁ (-1) α
private lemma sum_auxP_sub {N : ℕ} (hN : 2 ≤ N) (c₁ α : ℝ) :
    ∑ l : Fin N, auxP c₁ (splayPhase N l - α) = 0 := by
  simpa [auxP, sub_eq_add_neg] using sum_shift_lin_splay hN c₁ (-1) 0 α
private lemma sum_auxH5_sub {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ α : ℝ) :
    ∑ l : Fin N, auxH5 c₁ c₂ (splayPhase N l - α) = 2 * (N : ℝ) := by
  convert sum_shift_lin_splay hN (c₁ * c₂ - 3) (-(3 * c₁ + c₂)) 2 α using 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp [auxH5]; ring
  · ring
private lemma sum_auxH6_sub {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ α : ℝ) :
    ∑ l : Fin N, auxH6 c₁ c₂ (splayPhase N l - α) = 0 := by
  convert sum_shift_lin_splay hN (1 - c₁ * c₂) (c₁ + c₂) 0 α using 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp [auxH6]; ring
  · ring
private lemma sum_auxH5'_sub {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ α : ℝ) :
    ∑ l : Fin N, auxH5' c₁ c₂ (splayPhase N l - α) = 0 := by
  convert sum_shift_lin_splay hN (-(3 * c₁ + c₂)) (-(c₁ * c₂ - 3)) 0 α using 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp [auxH5']; ring
  · ring
private lemma sum_auxH6'_sub {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ α : ℝ) :
    ∑ l : Fin N, auxH6' c₁ c₂ (splayPhase N l - α) = 0 := by
  convert sum_shift_lin_splay hN (c₁ + c₂) (-(1 - c₁ * c₂)) 0 α using 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp [auxH6']; ring
  · ring

private lemma sum_pairPartialSum_mfcglHbar23 {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, (pairPartialSum (mfcglHbar2 c₁ c₂) (splayPhase N k) t +
        pairPartialSum (mfcglHbar3 c₁ c₂) (splayPhase N k) t) =
      (N : ℝ) * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4 * Real.cos t +
        c₁ * (1 + c₂ ^ 2) / 2 * Real.sin t) := by
  have hN2 : 2 ≤ N := by omega
  have hQ0 : ∑ k : Fin N, auxQ c₁ (splayPhase N k) = -(N : ℝ) := by
    simpa using sum_auxQ_sub hN2 c₁ 0
  have hP0 : ∑ k : Fin N, auxP c₁ (splayPhase N k) = 0 := by simpa using sum_auxP_sub hN2 c₁ 0
  have hPP : ∑ k : Fin N, auxP c₁ (t - splayPhase N k) * auxP c₁ (splayPhase N k) =
      (N : ℝ) * (((c₁ ^ 2 - 1) * Real.cos t - 2 * c₁ * Real.sin t) / 2) := by
    convert sum_conv_splay hN c₁ (-1) 0 c₁ (-1) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxP]; ring
    · ring
  simp_rw [pairPartialSum_mfcglHbar2, pairPartialSum_mfcglHbar3]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, neg_mul,
    Finset.sum_neg_distrib, hQ0, hP0, sum_auxP_sub hN2, sum_auxQ_sub hN2, hPP]
  dsimp [auxP']; ring

private lemma sum_triplePartialSum_mfcglHbar4 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum (mfcglHbar4 c₁ c₂) (splayPhase N k) (splayPhase N l) t =
      (N : ℝ) ^ 2 * ((1 + c₂ ^ 2) / 4 * (-2 * auxP' c₁ t + auxH7' c₁ c₂ t)) := by
  have hQ0 : ∑ k : Fin N, auxQ c₁ (splayPhase N k) = -(N : ℝ) := by simpa using sum_auxQ_sub hN c₁ 0
  have hP0 : ∑ k : Fin N, auxP c₁ (splayPhase N k) = 0 := by simpa using sum_auxP_sub hN c₁ 0
  have hH50 : ∑ k : Fin N, auxH5 c₁ c₂ (splayPhase N k) = 2 * (N : ℝ) := by
    simpa using sum_auxH5_sub hN c₁ c₂ 0
  have hH70 : ∑ k : Fin N, auxH7 c₁ c₂ (splayPhase N k) = 0 := by
    convert sum_lin_splay hN ((c₁ - c₂) / 2) (-(1 + c₁ * c₂) / 2) 0 using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxH7]; ring
    · ring
  simp_rw [triplePartialSum_mfcglHbar4]
  have hinner (k : Fin N) : ∑ l : Fin N, (1 + c₂ ^ 2) / 4 *
      (auxQ c₁ (splayPhase N l) * auxH5 c₁ c₂ (splayPhase N k) * auxP' c₁ t +
       auxQ c₁ (splayPhase N k) * auxQ c₁ (splayPhase N l) * auxH7' c₁ c₂ t +
       auxQ c₁ (splayPhase N l) * auxH5' c₁ c₂ t * auxP c₁ (splayPhase N k) +
       auxP c₁ t * auxQ c₁ (splayPhase N l) * auxH7 c₁ c₂ (splayPhase N k) +
       auxP c₁ t * auxH5 c₁ c₂ (splayPhase N l) * auxP c₁ (splayPhase N k) +
       auxQ c₁ (splayPhase N l) * auxP c₁ t * auxH7 c₁ c₂ (splayPhase N k)) =
      (1 + c₂ ^ 2) / 4 * (-(N : ℝ) * auxP' c₁ t * auxH5 c₁ c₂ (splayPhase N k) -
        (N : ℝ) * auxH7' c₁ c₂ t * auxQ c₁ (splayPhase N k) +
        (2 * (N : ℝ) * auxP c₁ t - (N : ℝ) * auxH5' c₁ c₂ t) * auxP c₁ (splayPhase N k) -
        2 * (N : ℝ) * auxP c₁ t * auxH7 c₁ c₂ (splayPhase N k)) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hQ0, hH50]; ring
  simp_rw [hinner]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hH50, hQ0, hP0,
    hH70]; ring

private lemma sum_triplePartialSum_mfcglHbar5 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum (mfcglHbar5 c₁ c₂) (splayPhase N k) (splayPhase N l) t = 0 := by
  have hP0 : ∑ k : Fin N, auxP c₁ (splayPhase N k) = 0 := by simpa using sum_auxP_sub hN c₁ 0
  have hH60 : ∑ k : Fin N, auxH6 c₁ c₂ (splayPhase N k) = 0 := by
    simpa using sum_auxH6_sub hN c₁ c₂ 0
  simp_rw [triplePartialSum_mfcglHbar5]; rw [Finset.sum_comm]
  have h1 (l : Fin N) : ∑ k : Fin N, (1 + c₂ ^ 2) / 4 *
      (auxQ c₁ (splayPhase N l - splayPhase N k) * auxH6 c₁ c₂ (splayPhase N k) * auxP' c₁ t +
       (-auxP c₁ (splayPhase N l - t) * auxH6 c₁ c₂ t +
         auxQ c₁ (splayPhase N l - t) * auxH6' c₁ c₂ t) * auxP c₁ (splayPhase N k) +
       auxP c₁ (t - splayPhase N l) * auxH6 c₁ c₂ (splayPhase N l) * auxP c₁ (splayPhase N k)) =
      ∑ k : Fin N, (1 + c₂ ^ 2) / 4 * (auxQ c₁ (splayPhase N l - splayPhase N k) *
        auxH6 c₁ c₂ (splayPhase N k) * auxP' c₁ t) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, hP0, mul_zero, add_zero]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 (k : Fin N) : ∑ l : Fin N, (1 + c₂ ^ 2) / 4 *
      (auxQ c₁ (splayPhase N l - splayPhase N k) * auxH6 c₁ c₂ (splayPhase N k) * auxP' c₁ t) =
      (1 + c₂ ^ 2) / 4 * (-(N : ℝ) * auxP' c₁ t) * auxH6 c₁ c₂ (splayPhase N k) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_auxQ_sub hN]; ring
  simp_rw [h2, ← Finset.mul_sum, hH60, mul_zero]

private lemma sum_triplePartialSum_mfcglHbar6 {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum (mfcglHbar6 c₁ c₂) (splayPhase N k) (splayPhase N l) t =
      (N : ℝ) ^ 2 * ((1 + c₂ ^ 2) *
        (-(2 * c₁ ^ 2 + c₁ * c₂ - 1) / 8 * Real.cos t + (3 * c₁ + c₂) / 8 * Real.sin t)) := by
  have hN2 : 2 ≤ N := by omega
  simp_rw [triplePartialSum_mfcglHbar6]
  have hinner (k : Fin N) : ∑ l : Fin N, (1 + c₂ ^ 2) / 4 *
      ((auxP c₁ (splayPhase N l - t) * auxH5 c₁ c₂ (splayPhase N k - t) +
          auxQ c₁ (splayPhase N l - t) * auxH5' c₁ c₂ (splayPhase N k - t)) * auxP c₁ t -
        auxQ c₁ (splayPhase N l - t) * auxH5 c₁ c₂ (splayPhase N k - t) * auxP' c₁ t +
       (-auxP c₁ (splayPhase N k - t) * auxQ c₁ (splayPhase N l - t) -
          auxQ c₁ (splayPhase N k - t) * auxP c₁ (splayPhase N l - t)) * auxH8 c₁ c₂ t +
       auxQ c₁ (splayPhase N k - t) * auxQ c₁ (splayPhase N l - t) * auxH8' c₁ c₂ t +
       (-auxQ c₁ (splayPhase N l - splayPhase N k) * auxH5' c₁ c₂ (t - splayPhase N k) *
          auxP c₁ (splayPhase N k) +
        auxP c₁ (t - splayPhase N k) * auxQ c₁ (splayPhase N l - splayPhase N k) *
          auxH8 c₁ c₂ (splayPhase N k)) +
       (-auxP c₁ (t - splayPhase N k) * auxH5 c₁ c₂ (splayPhase N l - splayPhase N k) *
          auxP c₁ (splayPhase N k) +
        auxQ c₁ (splayPhase N l - splayPhase N k) * auxP c₁ (t - splayPhase N k) *
          auxH8 c₁ c₂ (splayPhase N k))) =
      (1 + c₂ ^ 2) / 4 * (-(N : ℝ) * auxP c₁ t * auxH5' c₁ c₂ (splayPhase N k - t) +
        (N : ℝ) * auxP' c₁ t * auxH5 c₁ c₂ (splayPhase N k - t) +
        (N : ℝ) * auxH8 c₁ c₂ t * auxP c₁ (splayPhase N k - t) -
        (N : ℝ) * auxH8' c₁ c₂ t * auxQ c₁ (splayPhase N k - t) +
        (N : ℝ) * (auxH5' c₁ c₂ (t - splayPhase N k) * auxP c₁ (splayPhase N k) -
          2 * (auxP c₁ (t - splayPhase N k) * auxH8 c₁ c₂ (splayPhase N k)) -
          2 * (auxP c₁ (t - splayPhase N k) * auxP c₁ (splayPhase N k)))) := by
    simp only [← Finset.mul_sum, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      sum_auxP_sub hN2, sum_auxQ_sub hN2, sum_auxH5_sub hN2]; ring
  simp_rw [hinner]
  have hq1 : ∑ k : Fin N, auxH5' c₁ c₂ (t - splayPhase N k) * auxP c₁ (splayPhase N k) =
      (N : ℝ) * (((-(3 * c₁ + c₂) * c₁ - (c₁ * c₂ - 3)) * Real.cos t +
        ((3 * c₁ + c₂) - (c₁ * c₂ - 3) * c₁) * Real.sin t) / 2) := by
    convert sum_conv_splay hN (-(3 * c₁ + c₂)) (-(c₁ * c₂ - 3)) 0 c₁ (-1) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxH5', auxP]; ring
    · ring
  have hq2 : ∑ k : Fin N, auxP c₁ (t - splayPhase N k) * auxH8 c₁ c₂ (splayPhase N k) =
      (N : ℝ) * (((c₁ * (-(3 * c₁ + c₂) / 2) + (3 - c₁ * c₂) / 2) * Real.cos t +
        (c₁ * ((3 - c₁ * c₂) / 2) - (-(3 * c₁ + c₂) / 2)) * Real.sin t) / 2) := by
    convert sum_conv_splay hN c₁ (-1) 0 (-(3 * c₁ + c₂) / 2) ((3 - c₁ * c₂) / 2) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxP, auxH8]; ring
    · ring
  have hq3 : ∑ k : Fin N, auxP c₁ (t - splayPhase N k) * auxP c₁ (splayPhase N k) =
      (N : ℝ) * (((c₁ ^ 2 - 1) * Real.cos t - 2 * c₁ * Real.sin t) / 2) := by
    convert sum_conv_splay hN c₁ (-1) 0 c₁ (-1) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxP]; ring
    · ring
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_auxH5'_sub hN2, sum_auxH5_sub hN2, sum_auxP_sub hN2, sum_auxQ_sub hN2, hq1, hq2, hq3]
  dsimp [auxP', auxH8']; ring

private lemma sum_triplePartialSum_mfcglHbar7 {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum (mfcglHbar7 c₁ c₂) (splayPhase N k) (splayPhase N l) t =
      (N : ℝ) ^ 2 * ((1 + c₂ ^ 2) *
        ((c₁ ^ 2 + 1) * (c₁ * c₂ - 1) / 16 * Real.cos t -
          (c₁ + c₂) * (c₁ ^ 2 + 1) / 16 * Real.sin t)) := by
  have hN2 : 2 ≤ N := by omega
  simp_rw [triplePartialSum_mfcglHbar7]
  have hinner (k : Fin N) : ∑ l : Fin N, -(1 + c₂ ^ 2) / 4 *
      (-auxQ c₁ (splayPhase N l - splayPhase N k) * auxH6' c₁ c₂ (splayPhase N k - t) * auxP c₁ t +
       auxQ c₁ (splayPhase N l - splayPhase N k) * auxH6 c₁ c₂ (splayPhase N k - t) * auxP' c₁ t +
       (-auxP c₁ (splayPhase N l - t) * auxH6 c₁ c₂ (t - splayPhase N k) +
         auxQ c₁ (splayPhase N l - t) * auxH6' c₁ c₂ (t - splayPhase N k)) *
           auxP c₁ (splayPhase N k) +
       auxP c₁ (t - splayPhase N l) * auxH6 c₁ c₂ (splayPhase N l - splayPhase N k) *
         auxP c₁ (splayPhase N k)) =
      -(1 + c₂ ^ 2) / 4 * ((N : ℝ) * auxP c₁ t * auxH6' c₁ c₂ (splayPhase N k - t) -
        (N : ℝ) * auxP' c₁ t * auxH6 c₁ c₂ (splayPhase N k - t) -
        (N : ℝ) * (auxH6' c₁ c₂ (t - splayPhase N k) * auxP c₁ (splayPhase N k)) +
        ∑ l : Fin N, auxP c₁ (t - splayPhase N l) *
          auxH6 c₁ c₂ (splayPhase N l - splayPhase N k) * auxP c₁ (splayPhase N k)) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, add_mul, neg_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul, sum_auxQ_sub hN2, sum_auxP_sub hN2]; ring
  simp_rw [hinner]
  have hq1 : ∑ k : Fin N, auxH6' c₁ c₂ (t - splayPhase N k) * auxP c₁ (splayPhase N k) =
      (N : ℝ) * ((((c₁ + c₂) * c₁ - (1 - c₁ * c₂)) * Real.cos t +
        (-(c₁ + c₂) - (1 - c₁ * c₂) * c₁) * Real.sin t) / 2) := by
    convert sum_conv_splay hN (c₁ + c₂) (-(1 - c₁ * c₂)) 0 c₁ (-1) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxH6', auxP]; ring
    · ring
  have hq2 : ∑ k : Fin N, ∑ l : Fin N, auxP c₁ (t - splayPhase N l) *
      auxH6 c₁ c₂ (splayPhase N l - splayPhase N k) * auxP c₁ (splayPhase N k) =
      (N : ℝ) ^ 2 * ((-(c₁ ^ 3 * c₂ - 3 * c₁ ^ 2 - 3 * c₁ * c₂ + 1) * Real.cos t +
        (c₁ ^ 3 + 3 * c₁ ^ 2 * c₂ - 3 * c₁ - c₂) * Real.sin t) / 4) := by
    rw [Finset.sum_comm]
    have hl (l : Fin N) : ∑ k : Fin N, auxP c₁ (t - splayPhase N l) *
        auxH6 c₁ c₂ (splayPhase N l - splayPhase N k) * auxP c₁ (splayPhase N k) =
        auxP c₁ (t - splayPhase N l) * ((N : ℝ) *
          ((((1 - c₁ * c₂) * c₁ + (c₁ + c₂)) * Real.cos (splayPhase N l) +
            ((c₁ + c₂) * c₁ - (1 - c₁ * c₂)) * Real.sin (splayPhase N l)) / 2)) := by
      have hp := sum_conv_splay hN (1 - c₁ * c₂) (c₁ + c₂) 0 c₁ (-1) 0 (splayPhase N l)
      have hrew : ∑ k : Fin N, auxP c₁ (t - splayPhase N l) *
          auxH6 c₁ c₂ (splayPhase N l - splayPhase N k) * auxP c₁ (splayPhase N k) =
          auxP c₁ (t - splayPhase N l) * ∑ k : Fin N,
            ((1 - c₁ * c₂) * Real.cos (splayPhase N l - splayPhase N k) +
              (c₁ + c₂) * Real.sin (splayPhase N l - splayPhase N k) + 0) *
            (c₁ * Real.cos (splayPhase N k) + (-1) * Real.sin (splayPhase N k) + 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxH6, auxP]; ring
      rw [hrew, hp]; ring
    simp_rw [hl]
    convert sum_conv_splay hN c₁ (-1) 0
      ((N : ℝ) * (((1 - c₁ * c₂) * c₁ + (c₁ + c₂)) / 2))
      ((N : ℝ) * (((c₁ + c₂) * c₁ - (1 - c₁ * c₂)) / 2)) 0 t using 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp [auxP]; ring
    · ring
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_auxH6'_sub hN2, sum_auxH6_sub hN2, hq1, hq2]; ring

private lemma sum_triplePartialSum_mfcglHbar8 {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ t : ℝ) :
    ∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum (mfcglHbar8 c₁ c₂) (splayPhase N k) (splayPhase N l) t =
      (N : ℝ) ^ 2 * ((1 + c₂ ^ 2) *
        (-(c₁ ^ 2 + 1) / 8 * Real.cos t - c₂ * (c₁ ^ 2 + 1) / 8 * Real.sin t)) := by
  have hN2 : 2 ≤ N := by omega
  have hQ0 : ∑ k : Fin N, auxQ c₁ (splayPhase N k) = -(N : ℝ) := by
    simpa using sum_auxQ_sub hN2 c₁ 0
  have hH90 : ∑ k : Fin N, auxH9 c₁ c₂ (splayPhase N k) = 0 := by
    convert sum_lin_splay hN2 (c₁ + c₂) (c₁ * c₂ - 1) 0 using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxH9]; ring
    · ring
  simp_rw [triplePartialSum_mfcglHbar8]
  have hinner (k : Fin N) : ∑ l : Fin N, (1 + c₂ ^ 2) / 4 *
      (-auxQ c₁ (splayPhase N k) * auxP c₁ (splayPhase N l - t) * auxH9 c₁ c₂ t +
       auxQ c₁ (splayPhase N k) * auxQ c₁ (splayPhase N l - t) * auxH9' c₁ c₂ t +
       auxP c₁ t * auxQ c₁ (splayPhase N l - splayPhase N k) * auxH9 c₁ c₂ (splayPhase N k) +
       auxQ c₁ (splayPhase N l) * auxP c₁ (t - splayPhase N k) * auxH9 c₁ c₂ (splayPhase N k)) =
      (1 + c₂ ^ 2) / 4 * (-(N : ℝ) * auxH9' c₁ c₂ t * auxQ c₁ (splayPhase N k) -
        (N : ℝ) * auxP c₁ t * auxH9 c₁ c₂ (splayPhase N k) -
        (N : ℝ) * (auxP c₁ (t - splayPhase N k) * auxH9 c₁ c₂ (splayPhase N k))) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul, sum_auxP_sub hN2, sum_auxQ_sub hN2, hQ0]; ring
  simp_rw [hinner]
  have hq1 : ∑ k : Fin N, auxP c₁ (t - splayPhase N k) * auxH9 c₁ c₂ (splayPhase N k) =
      (N : ℝ) * (((c₁ * (c₁ + c₂) + (c₁ * c₂ - 1)) * Real.cos t +
        (c₁ * (c₁ * c₂ - 1) - (c₁ + c₂)) * Real.sin t) / 2) := by
    convert sum_conv_splay hN c₁ (-1) 0 (c₁ + c₂) (c₁ * c₂ - 1) 0 t using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [auxP, auxH9]; ring
    · ring
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hQ0, hH90, hq1]
  dsimp [auxH9']; ring

/-- Closed-form splay circulant coefficient $A_j$ for the MF-CGLE higher-order phase reduction when
$N \ge 3$. -/
noncomputable def mfcglSplayCoeff (N : ℕ) (c₁ c₂ ε : ℝ) (j : Fin N) : ℝ :=
  ((ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
      ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)) *
    Real.cos (splayPhase N j) +
   (ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2) +
      ε ^ 3 * ((1 + c₂ ^ 2) * (-c₁ ^ 3 - 3 * c₁ ^ 2 * c₂ + 11 * c₁ + c₂) / 16)) *
    Real.sin (splayPhase N j)) / (N : ℝ)

theorem mfcglSplayCoeff_def (N : ℕ) (c₁ c₂ ε : ℝ) (j : Fin N) :
    mfcglSplayCoeff N c₁ c₂ ε j =
      ((ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
          ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)) *
        Real.cos (splayPhase N j) +
       (ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2) +
          ε ^ 3 * ((1 + c₂ ^ 2) * (-c₁ ^ 3 - 3 * c₁ ^ 2 * c₂ + 11 * c₁ + c₂) / 16)) *
        Real.sin (splayPhase N j)) / (N : ℝ) := rfl

/-- For $N \ge 3$, `splayCoeff` applied to `mfcglHbar1`..`mfcglHbar8` equals `mfcglSplayCoeff`. -/
theorem mfcgl_splayCoeff_eq {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ ε : ℝ) (j : Fin N) :
    splayCoeff ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂) (mfcglHbar4 c₁ c₂)
        (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂) (mfcglHbar8 c₁ c₂) j =
      mfcglSplayCoeff N c₁ c₂ ε j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : 2 ≤ N := by omega
  rw [splayCoeff_def, mfcglSplayCoeff_def]; dsimp only
  simp only [Finset.sum_add_distrib]
  rw [deriv_mfcglHbar1, show (∑ k, pairPartialSum (mfcglHbar2 c₁ c₂) (splayPhase N k)
        (splayPhase N j)) + ∑ k, pairPartialSum (mfcglHbar3 c₁ c₂) (splayPhase N k)
        (splayPhase N j) = ∑ k, (pairPartialSum (mfcglHbar2 c₁ c₂) (splayPhase N k)
        (splayPhase N j) + pairPartialSum (mfcglHbar3 c₁ c₂) (splayPhase N k) (splayPhase N j))
      from (Finset.sum_add_distrib).symm, sum_pairPartialSum_mfcglHbar23 hN,
    sum_triplePartialSum_mfcglHbar4 hN2, sum_triplePartialSum_mfcglHbar5 hN2,
    sum_triplePartialSum_mfcglHbar6 hN, sum_triplePartialSum_mfcglHbar7 hN,
    sum_triplePartialSum_mfcglHbar8 hN]
  dsimp only [auxP', auxH7']; field_simp [hN0]; ring

private lemma splayEigenvalue_re_im {N : ℕ} (A : Fin N → ℝ) (p : Fin N) :
    (splayEigenvalue A p).re = ∑ j : Fin N, A j * (Real.cos ((p : ℕ) * splayPhase N j) - 1) ∧
      (splayEigenvalue A p).im = ∑ j : Fin N, A j * Real.sin ((p : ℕ) * splayPhase N j) := by
  have hexp (j : Fin N) :
      Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (p : ℕ) / (N : ℂ)) =
        Complex.exp (((p : ℕ) * splayPhase N j : ℝ) * Complex.I) := by
    rw [splayPhase_apply]; push_cast; congr 1; ring
  constructor <;> rw [splayEigenvalue_def]
  · rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.one_re]; ring
  · rw [Complex.im_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im, Complex.one_im]; ring

/-- Real part of the fundamental Fourier splay eigenvalues $\lambda_1$ and $\lambda_{N-1}$ for the
MF-CGLE when $N \ge 3$. -/
theorem mfcgl_splayEigenvalue_one_re {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ ε : ℝ) :
    let val := (ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
      ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)) / 2
    (splayEigenvalue (mfcglSplayCoeff N c₁ c₂ ε) ⟨1, by omega⟩).re = val ∧
      (splayEigenvalue (mfcglSplayCoeff N c₁ c₂ ε) ⟨N - 1, by omega⟩).re = val := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let C := ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
    ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)
  let S := ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2) +
    ε ^ 3 * ((1 + c₂ ^ 2) * (-c₁ ^ 3 - 3 * c₁ ^ 2 * c₂ + 11 * c₁ + c₂) / 16)
  have heval : ∑ j : Fin N, mfcglSplayCoeff N c₁ c₂ ε j * (Real.cos (splayPhase N j) - 1) =
      C / 2 := by
    convert sum_prod_lin_splay hN (C / (N : ℝ)) (S / (N : ℝ)) 0 1 0 (-1) using 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mfcglSplayCoeff_def]; dsimp only [C, S]; ring
    · field_simp [hN0]; ring
  refine ⟨?_, ?_⟩
  · rw [(splayEigenvalue_re_im _ _).1]; simpa using heval
  · rw [(splayEigenvalue_re_im _ _).1, ← heval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
    have hcos : ((N - 1 : ℕ) : ℝ) * splayPhase N j = -splayPhase N j + (j : ℕ) * (2 * Real.pi) := by
      rw [splayPhase_apply, Nat.cast_sub (by omega)]; field_simp [hN0]; ring
    simp only [hcos, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- All intermediate splay eigenvalues $\lambda_p$ ($2 \le p \le N - 2$) vanish identically for the
MF-CGLE higher-order phase reduction. -/
theorem mfcgl_splayEigenvalue_mid_eq_zero {N : ℕ} (c₁ c₂ ε : ℝ) (p : Fin N)
    (hp1 : 2 ≤ (p : ℕ)) (hp2 : (p : ℕ) ≤ N - 2) :
    splayEigenvalue (mfcglSplayCoeff N c₁ c₂ ε) p = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hqp1 : (p : ℕ) + 1 < N := by omega
  have hqm1_0 : 0 < (p : ℕ) - 1 := by omega
  have hqm1_N : (p : ℕ) - 1 < N := by omega
  obtain ⟨hre, him⟩ := splayEigenvalue_re_im (mfcglSplayCoeff N c₁ c₂ ε) p
  let C := (ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
    ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)) / (N : ℝ)
  let S := (ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2) +
    ε ^ 3 * ((1 + c₂ ^ 2) * (-c₁ ^ 3 - 3 * c₁ ^ 2 * c₂ + 11 * c₁ + c₂) / 16)) / (N : ℝ)
  have hAdd (j : Fin N) : ((p : ℕ) : ℝ) * splayPhase N j + splayPhase N j =
      (((p : ℕ) + 1 : ℕ) : ℝ) * splayPhase N j := by push_cast; ring
  have hSub (j : Fin N) : ((p : ℕ) : ℝ) * splayPhase N j - splayPhase N j =
      (((p : ℕ) - 1 : ℕ) : ℝ) * splayPhase N j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine Complex.ext ?_ ?_
  · rw [hre, Complex.zero_re]
    have hid (j : Fin N) : mfcglSplayCoeff N c₁ c₂ ε j *
        (Real.cos ((p : ℕ) * splayPhase N j) - 1) =
        (C / 2) * Real.cos ((((p : ℕ) + 1 : ℕ) : ℝ) * splayPhase N j) +
        (C / 2) * Real.cos ((((p : ℕ) - 1 : ℕ) : ℝ) * splayPhase N j) -
        C * Real.cos (splayPhase N j) +
        (S / 2) * Real.sin ((((p : ℕ) + 1 : ℕ) : ℝ) * splayPhase N j) -
        (S / 2) * Real.sin ((((p : ℕ) - 1 : ℕ) : ℝ) * splayPhase N j) -
        S * Real.sin (splayPhase N j) := by
      rw [mfcglSplayCoeff_def, ← hAdd j, ← hSub j, Real.cos_add, Real.cos_sub,
        Real.sin_add, Real.sin_sub]; dsimp only [C, S]; ring
    simp_rw [hid]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_cos_nat_mul_splayPhase (by omega) hqp1, sum_cos_nat_mul_splayPhase hqm1_0 hqm1_N,
      sum_sin_nat_mul_splayPhase (by omega) hqp1, sum_sin_nat_mul_splayPhase hqm1_0 hqm1_N,
      sum_cos_splayPhase hN2, sum_sin_splayPhase hN2]; ring
  · rw [him, Complex.zero_im]
    have hid (j : Fin N) : mfcglSplayCoeff N c₁ c₂ ε j * Real.sin ((p : ℕ) * splayPhase N j) =
        (C / 2) * Real.sin ((((p : ℕ) + 1 : ℕ) : ℝ) * splayPhase N j) +
        (C / 2) * Real.sin ((((p : ℕ) - 1 : ℕ) : ℝ) * splayPhase N j) +
        (S / 2) * Real.cos ((((p : ℕ) - 1 : ℕ) : ℝ) * splayPhase N j) -
        (S / 2) * Real.cos ((((p : ℕ) + 1 : ℕ) : ℝ) * splayPhase N j) := by
      rw [mfcglSplayCoeff_def, ← hAdd j, ← hSub j, Real.sin_add, Real.sin_sub,
        Real.cos_add, Real.cos_sub]; dsimp only [C, S]; ring
    simp_rw [hid]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sin_nat_mul_splayPhase (by omega) hqp1, sum_sin_nat_mul_splayPhase hqm1_0 hqm1_N,
      sum_cos_nat_mul_splayPhase hqm1_0 hqm1_N, sum_cos_nat_mul_splayPhase (by omega) hqp1]; ring

/-- Quadratic polynomial in $\varepsilon$ characterizing the $N \ge 3$ splay stability boundary in
the third-order MF-CGLE phase reduction. -/
def mfcglSplayQuad (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 2 * (c₂ ^ 2 + 1) * (c₂ * c₁ ^ 3 - 3 * c₁ * c₂ - 7 * c₁ ^ 2 + 5) +
    4 * ε * (1 - c₁ ^ 2) * (1 + c₂ ^ 2) + 16 * (1 + c₁ * c₂)

/-- Quadratic polynomial in $\varepsilon$ characterizing the $N \ge 3$ splay stability boundary in
the third-order isochron-based phase reduction of León and Pazó (2019). -/
def leonPazoSplayQuad (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 2 * (1 + c₂ ^ 2) * (2 - 2 * c₁ ^ 2 - 3 * c₁ * c₂ + c₁ ^ 3 * c₂) +
    2 * ε * (1 + c₂ ^ 2) * (1 - c₁ ^ 2) + 8 * (1 + c₁ * c₂)

private lemma mfcgl_splayEigenvalue_order2_re {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ ε : ℝ) :
    (splayEigenvalue
        (splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          0 0 0 0 0) ⟨1, by omega⟩).re =
      (ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4)) / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(splayEigenvalue_re_im _ _).1]
  have hcoeff (j : Fin N) :
      splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂) 0 0 0 0 0 j =
        ((ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4)) / (N : ℝ)) *
          Real.cos (splayPhase N j) +
        ((ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2)) / (N : ℝ)) *
          Real.sin (splayPhase N j) + 0 := by
    rw [splayCoeff_def]; dsimp only
    simp only [deriv_mfcglHbar1, sum_pairPartialSum_mfcglHbar23 hN, triplePartialSum_zero,
      add_zero, Finset.sum_const_zero, mul_zero]; field_simp [hN0]; ring
  convert sum_prod_lin_splay hN
    ((ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4)) / (N : ℝ))
    ((ε * (c₁ - c₂) + ε ^ 2 * (c₁ * (1 + c₂ ^ 2) / 2)) / (N : ℝ)) 0 1 0 (-1) using 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcoeff j]; simp only [Nat.cast_one, one_mul]; ring
  · field_simp [hN0]; ring

/-- Second-order splay stability boundary $\varepsilon_{0,2}$ for $N \ge 3$: for $\varepsilon \ne 0$
and $c_1^2 \ne 1$, the truncated $O(\varepsilon^2)$ splay eigenvalue has zero real part if and only
if $\varepsilon = 4(1 + c_1 c_2) / ((c_1^2 - 1)(1 + c_2^2))$. -/
theorem mfcgl_eps_02_iff {N : ℕ} (hN : 3 ≤ N) {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) (hc₁ : c₁ ^ 2 ≠ 1) :
    (splayEigenvalue
        (splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          0 0 0 0 0) ⟨1, by omega⟩).re = 0 ↔
      ε = 4 * (1 + c₁ * c₂) / ((c₁ ^ 2 - 1) * (1 + c₂ ^ 2)) := by
  have hden : (c₁ ^ 2 - 1) * (1 + c₂ ^ 2) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hc₁) (by positivity)
  rw [mfcgl_splayEigenvalue_order2_re hN]
  constructor
  · intro h
    have h' : ε * (ε * ((c₁ ^ 2 - 1) * (1 + c₂ ^ 2)) - 4 * (1 + c₁ * c₂)) = 0 := by linarith
    exact (eq_div_iff hden).mpr (by linarith [(mul_eq_zero.mp h').resolve_left hε])
  · intro h; rw [h]; field_simp [hden]; ring

/-- Third-order splay stability boundary $\varepsilon_{0,3}$ for $N \ge 3$: for $\varepsilon \ne 0$,
$\mathrm{Re}(\lambda_1) = 0$ if and only if `mfcglSplayQuad c₁ c₂ ε = 0`. -/
theorem mfcgl_eps_03_iff {N : ℕ} (hN : 3 ≤ N) {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) :
    (splayEigenvalue
        (splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
          (mfcglHbar8 c₁ c₂)) ⟨1, by omega⟩).re = 0 ↔ mfcglSplayQuad c₁ c₂ ε = 0 := by
  rw [show splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
      (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
      (mfcglHbar8 c₁ c₂) = mfcglSplayCoeff N c₁ c₂ ε from funext (mfcgl_splayCoeff_eq hN c₁ c₂ ε),
    (mfcgl_splayEigenvalue_one_re hN c₁ c₂ ε).1, mfcglSplayQuad]
  have hfac : (ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4) +
      ε ^ 3 * ((1 + c₂ ^ 2) * (c₁ ^ 3 * c₂ - 7 * c₁ ^ 2 - 3 * c₁ * c₂ + 5) / 16)) / 2 =
      (ε / 32) * (ε ^ 2 * (c₂ ^ 2 + 1) * (c₂ * c₁ ^ 3 - 3 * c₁ * c₂ - 7 * c₁ ^ 2 + 5) +
        4 * ε * (1 - c₁ ^ 2) * (1 + c₂ ^ 2) + 16 * (1 + c₁ * c₂)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (div_ne_zero hε (by norm_num))]

/-- Exact discrepancy between `mfcglSplayQuad` and twice `leonPazoSplayQuad`: their constant and
linear terms in $\varepsilon$ cancel identically, leaving only an $O(\varepsilon^2)$ difference. -/
theorem mfcgl_splay_sub_two_leonPazo (c₁ c₂ ε : ℝ) :
    mfcglSplayQuad c₁ c₂ ε - 2 * leonPazoSplayQuad c₁ c₂ ε =
      ε ^ 2 * (1 + c₂ ^ 2) * (1 - 3 * c₁ ^ 2 + 3 * c₁ * c₂ - c₁ ^ 3 * c₂) := by
  dsimp only [mfcglSplayQuad, leonPazoSplayQuad]; ring

/-- At $O(\varepsilon^2)$, the truncated MF-CGLE splay stability condition agrees identically with
the linear truncation of `leonPazoSplayQuad`. -/
theorem mfcgl_splay_order2_eq_leonPazo {N : ℕ} (hN : 3 ≤ N) {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) :
    (splayEigenvalue
        (splayCoeff (N := N) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          0 0 0 0 0) ⟨1, by omega⟩).re = 0 ↔
      leonPazoSplayQuad c₁ c₂ ε -
        ε ^ 2 * (1 + c₂ ^ 2) * (2 - 2 * c₁ ^ 2 - 3 * c₁ * c₂ + c₁ ^ 3 * c₂) = 0 := by
  rw [mfcgl_splayEigenvalue_order2_re hN, leonPazoSplayQuad]
  have hfac : (ε * (1 + c₁ * c₂) + ε ^ 2 * ((1 - c₁ ^ 2) * (1 + c₂ ^ 2) / 4)) / 2 =
      (ε / 16) * (ε ^ 2 * (1 + c₂ ^ 2) * (2 - 2 * c₁ ^ 2 - 3 * c₁ * c₂ + c₁ ^ 3 * c₂) +
        2 * ε * (1 + c₂ ^ 2) * (1 - c₁ ^ 2) + 8 * (1 + c₁ * c₂) -
        ε ^ 2 * (1 + c₂ ^ 2) * (2 - 2 * c₁ ^ 2 - 3 * c₁ * c₂ + c₁ ^ 3 * c₂)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (div_ne_zero hε (by norm_num))]

/-- At $c_2 = 1$, both the second-order splay eigenvalue ($N \ge 3$) and `mfcglSplayQuad` factor
out $(1 + c_1)$, making $c_1 = -1$ a common stability boundary for all $\varepsilon$. -/
theorem mfcgl_splay_c2_eq_one_factor {N : ℕ} (hN : 3 ≤ N) (c₁ ε : ℝ) :
    (splayEigenvalue
        (splayCoeff (N := N) ε (mfcglHbar1 c₁ 1) (mfcglHbar2 c₁ 1) (mfcglHbar3 c₁ 1)
          0 0 0 0 0) ⟨1, by omega⟩).re = (1 + c₁) * (ε * (2 + ε * (1 - c₁)) / 4) ∧
      mfcglSplayQuad c₁ 1 ε =
        (1 + c₁) * (2 * ε ^ 2 * (c₁ ^ 2 - 8 * c₁ + 5) + 8 * ε * (1 - c₁) + 16) := by
  rw [mfcgl_splayEigenvalue_order2_re hN, mfcglSplayQuad]; constructor <;> ring

end MFCGLSplay

/-! ### $N = 2$ antisynchrony stability and subscript-typo counterexample -/

section MFCGLAntisync

/-- Exact real part of the $N = 2$ antisynchronous higher-order stability eigenvalue $\lambda_1$
for the MF-CGLE: $\mathrm{Re}(\lambda_1) = \varepsilon(1 + c_1 c_2) -
\varepsilon^2 \frac{(1 + c_2^2)c_1^2}{2} +
\varepsilon^3 \frac{(1 + c_2^2)c_1^2(c_1 c_2 - 3)}{4}$. -/
theorem mfcgl_antisyncEigenvalue_one_re (c₁ c₂ ε : ℝ) :
    (splayEigenvalue
        (splayCoeff (N := 2) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
          (mfcglHbar8 c₁ c₂)) ⟨1, by omega⟩).re =
      ε * (1 + c₁ * c₂) - ε ^ 2 * ((1 + c₂ ^ 2) * c₁ ^ 2 / 2) +
        ε ^ 3 * ((1 + c₂ ^ 2) * c₁ ^ 2 * (c₁ * c₂ - 3) / 4) := by
  rw [(splayEigenvalue_re_im _ _).1, Fin.sum_univ_two]
  have hp0 : splayPhase 2 0 = 0 := by simp [splayPhase_apply]
  have hp1 : splayPhase 2 1 = Real.pi := by simp [splayPhase_apply]
  rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
  simp only [Fin.val_one, Nat.cast_one, one_mul, hp0, hp1, Real.cos_zero, sub_self, mul_zero,
    zero_add, Real.cos_pi, splayCoeff_def, Fin.sum_univ_two]
  simp only [deriv_mfcglHbar1, pairPartialSum_mfcglHbar2, pairPartialSum_mfcglHbar3,
    triplePartialSum_mfcglHbar4, triplePartialSum_mfcglHbar5, triplePartialSum_mfcglHbar6,
    triplePartialSum_mfcglHbar7, triplePartialSum_mfcglHbar8, auxP, auxP', auxQ, auxH5, auxH5',
    auxH6, auxH6', auxH7, auxH7', auxH8, auxH8', auxH9, auxH9', sub_zero, zero_sub, sub_self,
    Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_neg, Real.sin_neg]
  ring

/-- Quadratic polynomial in $\varepsilon$ characterizing the $N = 2$ antisynchrony stability
boundary in the third-order MF-CGLE phase reduction. -/
def mfcglAntisyncQuad (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 2 * (c₁ * c₂ - 3) - 2 * ε * (1 + c₂ ^ 2) * c₁ ^ 2 +
    4 * (1 + c₁ * c₂)

/-- Second-order antisynchrony stability boundary $\varepsilon_{a,2}$ at $N = 2$: for
$\varepsilon \ne 0$ and $c_1 \ne 0$, the truncated $O(\varepsilon^2)$ antisynchrony eigenvalue has
zero real part if and only if $\varepsilon = 2(1 + c_1 c_2) / (c_1^2 (1 + c_2^2))$. -/
theorem mfcgl_eps_a2_iff {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) (hc₁ : c₁ ≠ 0) :
    (splayEigenvalue
        (splayCoeff (N := 2) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          0 0 0 0 0) ⟨1, by omega⟩).re = 0 ↔
      ε = 2 * (1 + c₁ * c₂) / (c₁ ^ 2 * (1 + c₂ ^ 2)) := by
  have hden : c₁ ^ 2 * (1 + c₂ ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁) (by positivity)
  rw [(splayEigenvalue_re_im _ _).1, Fin.sum_univ_two]
  have hp0 : splayPhase 2 0 = 0 := by simp [splayPhase_apply]
  have hp1 : splayPhase 2 1 = Real.pi := by simp [splayPhase_apply]
  rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
  simp only [Fin.val_one, Nat.cast_one, one_mul, hp0, hp1, Real.cos_zero, sub_self, mul_zero,
    zero_add, Real.cos_pi, splayCoeff_def, Fin.sum_univ_two, deriv_mfcglHbar1,
    pairPartialSum_mfcglHbar2, pairPartialSum_mfcglHbar3, triplePartialSum_zero, auxP, auxP',
    auxQ, sub_zero, zero_sub, Real.sin_zero, Real.sin_pi, Real.cos_neg, Real.sin_neg]
  constructor
  · intro h
    have h' : ε * (ε * (c₁ ^ 2 * (1 + c₂ ^ 2)) - 2 * (1 + c₁ * c₂)) = 0 := by linarith
    exact (eq_div_iff hden).mpr (by linarith [(mul_eq_zero.mp h').resolve_left hε])
  · intro h; rw [h]; field_simp [hden]; ring

/-- Sharp third-order antisynchrony stability boundary $\varepsilon_{a,3}$ at $N = 2$: for
$\varepsilon \ne 0$, $\mathrm{Re}(\lambda_1) = 0$ if and only if
`mfcglAntisyncQuad c₁ c₂ ε = 0` (with linear term $-2 \varepsilon (1 + c_2^2) c_1^2$). -/
theorem mfcgl_eps_a3_iff {c₁ c₂ ε : ℝ} (hε : ε ≠ 0) :
    (splayEigenvalue
        (splayCoeff (N := 2) ε (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
          (mfcglHbar8 c₁ c₂)) ⟨1, by omega⟩).re = 0 ↔ mfcglAntisyncQuad c₁ c₂ ε = 0 := by
  rw [mfcgl_antisyncEigenvalue_one_re, mfcglAntisyncQuad]
  have hfac : ε * (1 + c₁ * c₂) - ε ^ 2 * ((1 + c₂ ^ 2) * c₁ ^ 2 / 2) +
      ε ^ 3 * ((1 + c₂ ^ 2) * c₁ ^ 2 * (c₁ * c₂ - 3) / 4) =
      (ε / 4) * (ε ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 2 * (c₁ * c₂ - 3) -
        2 * ε * (1 + c₂ ^ 2) * c₁ ^ 2 + 4 * (1 + c₁ * c₂)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (div_ne_zero hε (by norm_num))]

/-- At genuine MF-CGLE parameters $c_1 = 2, c_2 = 1 > 0$, the positive $N = 3$ third-order splay
boundary $\varepsilon_{0,3} = (-2 + 2\sqrt{15}) / 7 > 0$ and the positive $N = 2$ third-order
antisynchrony boundary $\varepsilon_{a,3} = (-2 + \sqrt{10}) / 2 > 0$ satisfy
$\mathrm{Re}(\lambda_1) = 0$ for $N = 3$ and $N = 2$ respectively, while substituting
$\varepsilon_{0,3}$ into the linear term $-2 \varepsilon_{0,3} (1 + c_2^2) c_1^2$ makes the
expression nonzero. -/
theorem counterexample_mfcgl_eps_a3_subscript_typo :
    let c₁ : ℝ := 2
    let c₂ : ℝ := 1
    let ε03 : ℝ := (-2 + 2 * Real.sqrt 15) / 7
    let εa3 : ℝ := (-2 + Real.sqrt 10) / 2
    0 < c₂ ∧ 0 < ε03 ∧ 0 < εa3 ∧
      (splayEigenvalue
        (splayCoeff (N := 3) ε03 (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
          (mfcglHbar8 c₁ c₂)) ⟨1, by omega⟩).re = 0 ∧
      (splayEigenvalue
        (splayCoeff (N := 2) εa3 (mfcglHbar1 c₁ c₂) (mfcglHbar2 c₁ c₂) (mfcglHbar3 c₁ c₂)
          (mfcglHbar4 c₁ c₂) (mfcglHbar5 c₁ c₂) (mfcglHbar6 c₁ c₂) (mfcglHbar7 c₁ c₂)
          (mfcglHbar8 c₁ c₂)) ⟨1, by omega⟩).re = 0 ∧
      εa3 ^ 2 * (1 + c₂ ^ 2) * c₁ ^ 2 * (c₁ * c₂ - 3) -
        2 * ε03 * (1 + c₂ ^ 2) * c₁ ^ 2 + 4 * (1 + c₁ * c₂) ≠ 0 := by
  intro c₁ c₂ ε03 εa3
  have hs15 : 1 < Real.sqrt 15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs10 : 2 < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hε03_pos : 0 < ε03 := by dsimp [ε03]; linarith
  have hεa3_pos : 0 < εa3 := by dsimp [εa3]; linarith
  have hq03 : mfcglSplayQuad c₁ c₂ ε03 = 0 := by
    dsimp [mfcglSplayQuad, c₁, c₂, ε03]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hqa3 : mfcglAntisyncQuad c₁ c₂ εa3 = 0 := by
    dsimp [mfcglAntisyncQuad, c₁, c₂, εa3]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  refine ⟨by norm_num, hε03_pos, hεa3_pos,
    (mfcgl_eps_03_iff (by omega) hε03_pos.ne').mpr hq03,
    (mfcgl_eps_a3_iff hεa3_pos.ne').mpr hqa3, fun htypo ↦ ?_⟩
  have heq : ε03 = εa3 := by dsimp [mfcglAntisyncQuad, c₁, c₂] at hqa3 htypo; linarith
  dsimp [mfcglSplayQuad, mfcglAntisyncQuad, c₁, c₂] at hq03 hqa3
  rw [heq] at hq03
  have hsq1 : εa3 ^ 2 = 1 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h1 | h1 <;> linarith

end MFCGLAntisync

end Papers.arxiv_2310_02725.HigherOrder
